import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Moments).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Moments").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Moments." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    if modules.contains mod then throw <| IO.userError s!"repeated module {mod}"
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo a =>
        unless a.safety == .safe do throw <| IO.userError s!"unexpected safety flag {c.name}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  unless modules.toList.length == 138 do throw <| IO.userError "module count mismatch"
  for key in [`Moments.av.congr, `Moments.av.mono, `Moments.av.nonneg,
      `Moments.av.const, `Moments.av.add, `Moments.av.sub,
      `Moments.av.mul, `Moments.av.mul_right, `Moments.av.sum,
      `Moments.av.swap, `Moments.av.product, `Moments.av.change,
      `Moments.av.indicator, `Moments.av.pi_prod, `Moments.weight_nonneg,
      `Moments.weight_le, `Moments.weight_zero, `Moments.weight_loss,
      `Moments.w_loss_sq, `Moments.w_loss_two, `Moments.sum_1_n,
      `Moments.sum_mult, `Moments.Radial.slope_succ, `Moments.Radial.slope_identity,
      `Moments.Radial.poly_deriv, `Moments.Radial.slit, `Moments.Radial.rest_deriv,
      `Moments.Period.geometric_sum, `Moments.Period.by_parts, `Moments.Period.harmonic,
      `Moments.Period.harmonic_scale, `Moments.Period.phase, `Moments.Radial.line_norm,
      `Moments.Radial.inside, `Moments.Radial.denominator, `Moments.Radial.kernel_int,
      `Moments.Radial.integral_rest, `Moments.Radial.kernel_bound, `Moments.Radial.rest_bound,
      `Moments.Uses.expand, `Moments.Uses.mul, `Moments.Uses.comp,
      `Moments.Uses.split, `Moments.chi_vals, `Moments.chi_abs,
      `Moments.sign_formula, `Moments.scaling_mem, `Moments.scaling_card,
      `Moments.geom_le_four, `Moments.geom_icc, `Moments.Sites.r1,
      `Moments.Sites.wp, `Moments.Sites.wu, `Moments.Sites.w1,
      `Moments.Sites.degree_le, `Moments.Sites.in_layer, `Moments.Sites.in_below,
      `Moments.Sites.by_degree, `Moments.Sites.layer_le, `Moments.Sites.layer_total,
      `Moments.Price.const, `Moments.Price.weaken, `Moments.Price.left,
      `Moments.Price.right, `Moments.Price.multiply, `Moments.Price.power,
      `Moments.Price.sum, `Moments.Price.product, `Moments.Price.local_sum,
      `Moments.Obstruction.fixed_le, `Moments.Obstruction.frob2, `Moments.Obstruction.flip] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Moments.Obstruction.trace_fixed, `Moments.Obstruction.fixed_card, `Moments.Orbits.multiplicity,
      `Moments.Orbits.sum_formula, `Moments.Orbits.mass, `Moments.Orbits.exists_character,
      `Moments.Orbits.compare, `Moments.Radial.rho_pos, `Moments.Radial.rho_lt,
      `Moments.Radial.rho_power, `Moments.Radial.radial_gap, `Moments.Radial.absorb,
      `Moments.Sites.cubic, `Moments.Sites.fourth, `Moments.Sites.block_sum,
      `Moments.Sites.low_sum, `Moments.coordinate_av, `Moments.reference,
      `Moments.Radial.rational_re, `Moments.Radial.tapered, `Moments.Radial.shifted_norm,
      `Moments.Radial.shifted, `Moments.Radial.root_score, `Moments.Poly.nn,
      `Moments.Poly.series, `Moments.Poly.abs_finite, `Moments.Poly.remainder,
      `Moments.Poly.twice_abs, `Moments.Poly.error, `Moments.Obstruction.sign_flip,
      `Moments.Obstruction.half_order, `Moments.Obstruction.line_power, `Moments.Obstruction.value,
      `Moments.Obstruction.character_sum, `Moments.Obstruction.cover_points, `Moments.evaluation,
      `Moments.pi_patch, `Moments.joint_counts, `Moments.equal_fibers,
      `Moments.Poly.two_inv, `Moments.Poly.damp, `Moments.Poly.relative,
      `Moments.Poly.success, `Moments.Poly.price, `Moments.Radial.real_part,
      `Moments.Radial.poly_trace, `Moments.Radial.weight_scale, `Moments.Radial.selected,
      `Moments.Radial.root_filter, `Moments.section_exact, `Moments.powerCost_nonneg,
      `Moments.even_nonneg, `Moments.even_abs, `Moments.exp_symm,
      `Moments.power_exp, `Moments.Spectrum.factor_pos, `Moments.Spectrum.leading_pos,
      `Moments.Spectrum.rank_le, `Moments.Spectrum.rank_sum, `Moments.Spectrum.tr_abs,
      `Moments.Spectrum.weight_eq, `Moments.Spectrum.logWeight_eq, `Moments.Spectrum.logWeight_le,
      `Moments.Spectrum.one_limit, `Moments.Spectrum.single_limit, `Moments.Spectrum.central_prod,
      `Moments.Spectrum.leading_limit, `Moments.Obstruction.unit_eq_one, `Moments.Obstruction.extremal_rank,
      `Moments.Obstruction.elliptic, `Moments.Obstruction.ExampleTrace.peak, `Moments.Fejer.retreat] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Moments.Fejer.side, `Moments.Fejer.kernel, `Moments.Fejer.lower,
      `Moments.Period.trace, `Moments.Sites.divisor_twice, `Moments.Sites.shorter_places,
      `Moments.Sites.keep_one, `Moments.Sites.product_density, `Moments.Sites.sieve_tail,
      `Moments.Sites.small_length, `Moments.analytic_below, `Moments.Below.level_le,
      `Moments.Below.all_le, `Moments.Below.le_tower, `Moments.Below.tower_le,
      `Moments.Below.witness, `Moments.Arithmetic.identify, `Moments.Residue.weight,
      `Moments.small_exact, `Moments.jet_loss, `Moments.Sites.closed_trace,
      `Moments.Sites.square_taper, `Moments.Sites.second_taper, `Moments.Sites.taper_trace,
      `Moments.Sites.weight_trace, `Moments.Obstruction.height_eq, `Moments.Obstruction.relative,
      `Moments.Obstruction.height_log, `Moments.Obstruction.threshold, `Moments.Obstruction.scaled_cost,
      `Moments.Obstruction.threshold_gap, `Moments.triangular_power, `Moments.mult_linear_prod,
      `Moments.Realization.characteristic, `Moments.Realization.rank_multiplicity, `Moments.Kummer.rank_order,
      `Moments.sieve_union, `Moments.sieve_error, `Moments.baseMass_pos,
      `Moments.sieve_eventually, `Moments.positive_density, `Moments.Arithmetic.raw_nonneg,
      `Moments.Arithmetic.absolute, `Moments.Arithmetic.normalized_determinant, `Moments.Spectrum.square_trace,
      `Moments.Spectrum.square_component, `Moments.Spectrum.omit_conj, `Moments.Spectrum.omit_norm,
      `Moments.Spectrum.omit_fixed, `Moments.Spectrum.omit_pair, `Moments.Spectrum.paired,
      `Moments.Spectrum.real_leading, `Moments.Covers.binary, `Moments.Covers.classification,
      `Moments.Covers.bounded, `Moments.Covers.volume, `Moments.step_pos,
      `Moments.step_dvd, `Moments.step_mul, `Moments.Legs.scale_pos,
      `Moments.Legs.beta_abs, `Moments.Legs.base_pos, `Moments.Legs.base_multiple,
      `Moments.Legs.exp_moment, `Moments.Legs.first_pair, `Moments.Legs.second_pair,
      `Moments.Legs.cutoff, `Moments.Spectrum.center_complex, `Moments.Spectrum.factor_complex,
      `Moments.Spectrum.determinant_limit, `Moments.Spectrum.leading_term, `Moments.Spectrum.smaller_order] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Moments.Spectrum.order_unique, `Moments.Cyclic.phases_card, `Moments.Cyclic.roots_card,
      `Moments.Cyclic.inverse_index, `Moments.Cyclic.reduced_fibre, `Moments.Cyclic.power_fibre,
      `Moments.Covers.count, `Moments.Covers.test_average, `Moments.Covers.inhabited,
      `Moments.Covers.comparison, `Moments.Legs.covariance, `Moments.Legs.prime_square,
      `Moments.Cyclic.pair_fibre, `Moments.Cyclic.pair_count, `Moments.Cyclic.fixed_count,
      `Moments.Sites.jet_antitone, `Moments.Sites.product_limit, `Moments.levy_nonneg,
      `Moments.fee_nonneg, `Moments.shift_bound, `Moments.mixture_sharp,
      `Moments.mixture_coarse, `Moments.Coeff.bill_pos, `Moments.Coeff.uses,
      `Moments.Coeff.price, `Moments.ProductLaw.local_mgf, `Moments.ProductLaw.factors,
      `Moments.Legs.totalCost, `Moments.Legs.logarithmic_coefficient, `Moments.cosh_lower,
      `Moments.log_lower, `Moments.log_cosh_lower, `Moments.interpolate_exp,
      `Moments.mixture_floor, `Moments.local_log, `Moments.two_sided_sieve,
      `Moments.uniform_density, `Moments.count_exact, `Moments.character_asymptotic,
      `Moments.Sites.single_place, `Moments.Sites.all_powers, `Moments.ProductLaw.bounded_exp,
      `Moments.ProductLaw.sharp, `Moments.ProductLaw.coarse, `Moments.ProductLaw.outside,
      `Moments.Obstruction.Test.count_upper, `Moments.Obstruction.Test.mass, `Moments.Control.monotone,
      `Moments.Control.with_tilt, `Moments.Control.join, `Moments.Control.complete,
      `Moments.Sites.term_le, `Moments.Sites.higher, `Moments.Sites.two_powers,
      `Moments.Fejer.order_lt, `Moments.Fejer.order_pos, `Moments.Fejer.scale_ge,
      `Moments.Fejer.test, `Moments.Fejer.mask_mul, `Moments.Fejer.peak,
      `Moments.Fejer.filter_identity, `Moments.Fejer.peak_bound, `Moments.Packet.estimate,
      `Moments.Sites.PointData.count, `Moments.goodTax_pos, `Moments.ProductLaw.two_tilt,
      `Moments.ProductLaw.taylor_exp, `Moments.Legs.is_test, `Moments.Legs.test_eq,
      `Moments.Legs.test_terms, `Moments.Legs.contribution, `Moments.with_power] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Moments.gaussian_cost, `Moments.failTax_pos, `Moments.fail_exp,
      `Moments.Legs.amount_nonneg, `Moments.Legs.margin_le, `Moments.Legs.allowance,
      `Moments.Legs.site_total, `Moments.Legs.cost_at, `Moments.Legs.envelope,
      `Moments.failure_ge, `Moments.fail_control, `Moments.energy_nn,
      `Moments.overlap_nn, `Moments.price_dot, `Moments.scaled_charge,
      `Moments.dot_shift, `Moments.markedCost_nn, `Moments.Control.marked,
      `Moments.cube_dom, `Moments.depth_cost, `Moments.depth_saving,
      `Moments.pass_control, `Moments.choose_grid, `Moments.cut_step,
      `Moments.cut_zero, `Moments.cut_pos, `Moments.cut_mono,
      `Moments.width_ge, `Moments.width_step, `Moments.width_end,
      `Moments.width_card, `Moments.width_identity, `Moments.Sites.degree_budget,
      `Moments.Sites.square_budget, `Moments.Sites.marker_dot, `Moments.Sites.prime_estimate,
      `Moments.Legs.mono_scale, `Moments.Legs.line_size, `Moments.Legs.quad_size,
      `Moments.Grid.min_width, `Moments.Grid.grow, `Moments.Grid.small,
      `Moments.Grid.length, `Moments.Grid.large_d, `Moments.Grid.ratio,
      `Moments.Grid.rollback, `Moments.Grid.savings, `Moments.Grid.total,
      `Moments.Grid.total_two, `Moments.Grid.truncation, `Moments.Grid.reserve,
      `Moments.Sites.linear_abs, `Moments.Sites.marker_short, `Moments.Sites.marker_size,
      `Moments.Lens.hp, `Moments.Lens.mp, `Moments.Lens.upper,
      `Moments.Lens.boost_ge, `Moments.Lens.excess_pos, `Moments.Lens.spare,
      `Moments.Lens.short_absorb, `Moments.fourth_dom, `Moments.Grid.extra_bounds,
      `Moments.Grid.extra_cost, `Moments.Grid.penalty, `Moments.Sites.slice_deg,
      `Moments.Sites.separate, `Moments.Sites.combine, `Moments.Sites.partition,
      `Moments.Sites.mass_nonneg, `Moments.Sites.block_mass, `Moments.Coeff.delta_abs] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Moments.Coeff.initial, `Moments.Lens.trigger, `Moments.Lens.min_length,
      `Moments.speed_ge, `Moments.speed_pos, `Moments.speed_le,
      `Moments.capacity_pos, `Moments.in_cell, `Moments.lane_edges,
      `Moments.lane_lt, `Moments.lane_cut, `Moments.Coeff.prefix_nn,
      `Moments.Coeff.prefix_raw, `Moments.Coeff.prefix_control, `Moments.quot_cast,
      `Moments.cell_inj, `Moments.cell_total, `Moments.cell_gap,
      `Moments.cell_short, `Moments.densityCost_ge, `Moments.cell_capacity,
      `Moments.Coeff.pass_one, `Moments.Coeff.pass_product, `Moments.Coeff.separate_constant,
      `Moments.scaled_zero, `Moments.Lens.stretch, `Moments.Lens.normalized,
      `Moments.Lens.slope_bound, `Moments.Lens.split, `Moments.allowance_ge,
      `Moments.coefficient_nonneg, `Moments.threshold_parts, `Moments.Sites.vanish,
      `Moments.Sites.supported, `Moments.Sites.site_bound, `Moments.Sites.collect,
      `Moments.Sites.signal_sum, `Moments.signed_error, `Moments.Coeff.pay,
      `Moments.Coeff.signed, `Moments.Sites.overlap_layer, `Moments.Sites.energy_layer,
      `Moments.Sites.overlap_bound, `Moments.Sites.energy_bound, `Moments.Run.nonneg,
      `Moments.Run.cut_info, `Moments.Run.initial_pass, `Moments.Run.exponent_bound,
      `Moments.Run.final_exp, `Moments.Run.fail_exp_bound, `Moments.telescope_two,
      `Moments.two_sum, `Moments.barrier_pos, `Moments.detect_cell,
      `Moments.Lens.detect, `Moments.passMajor_nn, `Moments.failMajor_nn,
      `Moments.Run.pass_at, `Moments.Run.first_failure, `Moments.Run.prefix_ok,
      `Moments.Run.failed_ok, `Moments.Run.pay_charge, `Moments.Run.value,
      `Moments.mainTerm_nn, `Moments.exp_spare, `Moments.Run.final_value,
      `Moments.Run.failed_value, `Moments.Run.sum_cutoffs, `Moments.Run.sum_blocks,
      `Moments.Run.integrated, `Moments.front_nn, `Moments.comparison_theorem] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Moments.fixed_scale, `Moments.ordinary, `Moments.Sites.trace_mono,
      `Moments.Legs.slack_bounds, `Moments.Legs.derive, `Moments.rate_pos,
      `Moments.Covers.rate_eq, `Moments.prepared, `Moments.Legs.arith_eq,
      `Moments.Legs.admissible, `Moments.Legs.analytic_mixed, `Moments.Legs.complete_mixed,
      `Moments.Spectrum.pairs_abs, `Moments.Spectrum.sym_abs, `Moments.Spectrum.alt_abs,
      `Moments.TraceData.trace, `Moments.EulerData.euler, `Moments.Params.gp,
      `Moments.Params.cp, `Moments.Params.slope_ge, `Moments.Params.slope_pos,
      `Moments.Params.span_pos, `Moments.Params.span_le, `Moments.Params.scale_ge,
      `Moments.Params.roll_ge, `Moments.Params.defect_ge, `Moments.Params.load_ge,
      `Moments.Params.load_pos, `Moments.Params.load_cost, `Moments.Params.load_size,
      `Moments.wall_ge, `Moments.exp_half_square, `Moments.choose_level,
      `Moments.Level.hp, `Moments.Level.lp, `Moments.Level.hR,
      `Moments.Level.rp, `Moments.Level.huge, `Moments.Level.many,
      `Moments.Level.roll_le, `Moments.Level.mass, `Moments.Level.grid_scale,
      `Moments.Level.base_cost, `Moments.Level.fourth, `Moments.Level.span_control,
      `Moments.focus_at, `Moments.Focus.initial, `Moments.Focus.lost_length,
      `Moments.Focus.order_cost, `Moments.Focus.order_upper, `Moments.Focus.order_simple,
      `Moments.Focus.floor_correction, `Moments.Focus.order_floor, `Moments.Focus.order_lower,
      `Moments.Focus.order_two, `Moments.lane_log, `Moments.Level.logs,
      `Moments.Level.row_identity, `Moments.Focus.log_saving, `Moments.tilt_pos,
      `Moments.tilt_mild, `Moments.Focus.tilt_variance, `Moments.Focus.tilt_bias,
      `Moments.Focus.ratio, `Moments.Focus.power_ratio, `Moments.Obstruction.rate_offset,
      `Moments.Obstruction.second_order, `Moments.Frame.cell_budget, `Moments.Frame.fees,
      `Moments.Obstruction.peak_frequency, `Moments.Obstruction.exp_comparison, `Moments.Obstruction.necessary] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Moments.Obstruction.no_sublinear, `Moments.Obstruction.leading_limit, `Moments.Obstruction.second_limit,
      `Moments.hit_nn, `Moments.markov_weighted, `Moments.Frame.cell_moment,
      `Moments.Conductor.span, `Moments.Conductor.coarse, `Moments.TwistData.dim_ge,
      `Moments.TwistData.monitor, `Moments.toll_nonneg, `Moments.penalty_split,
      `Moments.Focus.log_cost, `Moments.Focus.row_rate, `Moments.Focus.penalty_rate,
      `Moments.toll_short, `Moments.toll_long, `Moments.toll_total,
      `Moments.level_total, `Moments.tail_nn, `Moments.tail_le,
      `Moments.Frame.witness, `Moments.Frame.union, `Moments.Params.major_nn,
      `Moments.Frame.hit_estimate, `Moments.Frame.across, `Moments.Level.absorb,
      `Moments.rate_mono, `Moments.decay_pos, `Moments.decay_mono,
      `Moments.Params.factor_nn, `Moments.Frame.large_tail, `Moments.Frame.full_tower,
      `Moments.endpoint, `Moments.subcritical, `Moments.log_increment,
      `Moments.rate_increment, `Moments.Credit.compare, `Moments.Credit.bounded,
      `Moments.repay, `Moments.shift_log, `Moments.decay_relax,
      `Moments.Legs.to_frame, `Moments.Legs.weighted_tower, `Moments.Legs.complete_tower,
      `Moments.item_pos, `Moments.allocation, `Moments.exp_series,
      `Moments.Geometry.nonneg, `Moments.Geometry.traces, `Moments.Geometry.spectral,
      `Moments.no_exponent, `Moments.unweighted, `Moments.full_probability,
      `Moments.rank_tail, `Moments.critical_mean, `Moments.Frame.critical,
      `Moments.Obstruction.Test.chance_eq, `Moments.Obstruction.second_order_probability, `Moments.RankChoice.order,
      `Moments.Covers.field_size, `Moments.Family.analytic_formula, `Moments.Family.arithmetic_formula,
      `Moments.Family.identify, `Moments.Family.monitor, `Moments.ProductLaw.local_factor,
      `Moments.ProductLaw.log_size, `Moments.independent_exponent, `Moments.Cyclic.sum_boole_nat,
      `Moments.Cyclic.nonzero, `Moments.Cyclic.sum_counts, `Moments.Cyclic.sum_fixed] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Moments.Cyclic.Split.diagonal, `Moments.Cyclic.Split.along, `Moments.Merge.collect,
      `Moments.Merge.collect_pair, `Moments.Merge.exponent, `Moments.Merge.moment,
      `Moments.positive_axis, `Moments.Arithmetic.AllPlaces.positive, `Moments.Arithmetic.AllPlaces.order,
      `Moments.Arithmetic.AllPlaces.bsd, `Moments.Family.from_complex, `Moments.Legs.form_bound,
      `Moments.Legs.form_nonnegative, `Moments.Legs.covariance_positive, `Moments.Legs.with_credit,
      `Moments.Legs.critical, `Moments.Legs.endpoint_moment, `Moments.Legs.complete_credit,
      `Moments.Spectrum.rank_mono, `Moments.Legs.defect_nonneg, `Moments.Legs.defect_zero,
      `Moments.Legs.diagonal_identity, `Moments.Legs.diagonal_nonneg, `Moments.Legs.diagonal_completion,
      `Moments.Legs.diagonal_bound, `Moments.Legs.diagonal_zero, `Moments.Legs.diagonal_min,
      `Moments.Cyclic.upper_split, `Moments.Cyclic.symmetric_square, `Moments.Article.sharp_rank,
      `Moments.Article.epsilon_rank, `Moments.Cyclic.slots, `Moments.Cyclic.split_bias,
      `Moments.Cyclic.double_slots, `Moments.Cyclic.split_variance, `Moments.Cyclic.integral_exponent,
      `Moments.Legs.variance_nn, `Moments.Legs.variance_zero, `Moments.Legs.off_diagonal,
      `Moments.Legs.lower_exponent, `Moments.Legs.exponent_minimum, `Moments.Legs.exponent_nonnegative,
      `Moments.Legs.exponent_zero, `Moments.Article.mixed, `Moments.Article.tower_tail,
      `Moments.Article.critical, `Moments.Article.critical_endpoint, `Moments.Examples.exponent,
      `Moments.Examples.ordinary, `Moments.Examples.symplectic, `Moments.Examples.product,
      `Moments.Article.coefficient, `Moments.Article.analytic, `Moments.Article.arithmetic,
      `Moments.Article.analytic_tower, `Moments.Article.arithmetic_tower] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
