import Schlafli
import Lean.Util.CollectAxioms

example : Schlafli.LocalConformal35 := Schlafli.verified_local_conformal35
example : ¬ Schlafli.LocalMetricTarget 3 4 (fun a => 0 < a) :=
  Schlafli.verified_not_local_conformal34

#check Schlafli.Sharpness.analytic_germ_no_conformal_four
#print axioms Schlafli.verified_local_conformal35
#print axioms Schlafli.Sharpness.analytic_germ_no_conformal_four
#print axioms Schlafli.verified_not_local_conformal34

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Schlafli.verified_local_conformal35,
                ``Schlafli.Sharpness.analytic_germ_no_conformal_four,
                ``Schlafli.verified_not_local_conformal34] do
    for dep in (← Lean.collectAxioms name) do
      unless allowed.contains dep do
        throwError "Unapproved axiom {dep} in {name}"
