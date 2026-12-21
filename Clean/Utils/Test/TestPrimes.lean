module

public import Clean.Gadgets.Addition32.Addition32Full
public import Clean.Utils.Primes

@[expose] public section

/-!
# Axiom pins for the small field primes

Pins the axioms of the ten `Fact` instances in `Clean.Utils.Primes` and of one gadget soundness
theorem over `pBabybear`. A proof that relies on native evaluation adds an axiom to the output
of `#print axioms`, and the build of this module then fails.
-/

open Clean

namespace TestPrimes

-- The primality instances depend only on the three standard axioms.

/-- info: 'prime1009' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prime1009

/-- info: 'primeBabybear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms primeBabybear

/-- info: 'primeMersenne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms primeMersenne

/-- info: 'primeSHA256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms primeSHA256

-- The bound instances depend only on the three standard axioms. `Clean.Utils.Primes` declares
-- them without a name, so each guard uses the name that Lean generates. The name with the suffix
-- `_1` is the second declaration of `Fact (pBabybear > 2^16 + 2^8)`.

/--
info: 'instFactGtNatPSHA256HPowOfNat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms instFactGtNatPSHA256HPowOfNat

/--
info: 'instFactGtNatPBabybearOfNat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms instFactGtNatPBabybearOfNat

/--
info: 'instFactGtNatPBabybearHAddHPowOfNat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms instFactGtNatPBabybearHAddHPowOfNat

/--
info: 'instFactGtNatPMersenneOfNat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms instFactGtNatPMersenneOfNat

/--
info: 'instFactGtNatPBabybearHAddHPowOfNat_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms instFactGtNatPBabybearHAddHPowOfNat_1

/--
info: 'instFactGtNatPMersenneHAddHPowOfNat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms instFactGtNatPMersenneHAddHPowOfNat

-- A gadget soundness theorem over `pBabybear` depends only on the three standard axioms.

/-- `Gadgets.Addition32Full.soundness` holds at `p := pBabybear`. -/
theorem addition32Full_soundness_pBabybear :
    Soundness (F pBabybear) (Gadgets.Addition32Full.main (p := pBabybear))
      Gadgets.Addition32Full.Assumptions Gadgets.Addition32Full.Spec :=
  Gadgets.Addition32Full.soundness

/--
info: 'TestPrimes.addition32Full_soundness_pBabybear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms addition32Full_soundness_pBabybear

end TestPrimes
