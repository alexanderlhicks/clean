module

public import Mathlib.Data.ZMod.Basic
import CompPoly.Fields.PrattCertificate

@[expose] public section

/-!
# Small field primes

Defines the primes `p1009`, `pBabybear`, `pMersenne` and `pSHA256`, with `Fact` instances for
primality and for the lower bounds that gadgets assume. The kernel checks each primality proof
through a Pratt certificate that CompPoly's `pratt` tactic computes.
`CompPoly.Fields.PrattCertificate` is a private import, so this module does not re-export it.
-/

def p1009 := 1009
def pBabybear := 15 * 2^27 + 1
def pMersenne := 2^31 - 1
def pSHA256 := 2^34 + 25  -- 34-bit prime, p > 2^33 for SHA256 Add32 soundness

/-- `p1009` is prime. -/
instance prime1009 : Fact (p1009.Prime) := ⟨by unfold p1009; pratt⟩
/-- The BabyBear modulus `pBabybear = 2013265921` is prime. -/
instance primeBabybear : Fact (pBabybear.Prime) := ⟨by unfold pBabybear; pratt⟩
/-- The Mersenne modulus `pMersenne = 2147483647` is prime. -/
instance primeMersenne : Fact (pMersenne.Prime) := ⟨by unfold pMersenne; pratt⟩
/-- `pSHA256 = 17179869209` is prime. -/
instance primeSHA256 : Fact (pSHA256.Prime) := ⟨by unfold pSHA256; pratt⟩

instance : Fact (pSHA256 > 2^33) := ⟨by norm_num [pSHA256]⟩
instance : Fact (pBabybear > 512) := ⟨by norm_num [pBabybear]⟩
instance : Fact (pBabybear > 2^16 + 2^8) := ⟨by norm_num [pBabybear]⟩
instance : Fact (pMersenne > 512) := ⟨by norm_num [pMersenne]⟩

instance : Fact (pBabybear > 2^16 + 2^8) := ⟨by norm_num [pBabybear]⟩
instance : Fact (pMersenne > 2^16 + 2^8) := ⟨by norm_num [pMersenne]⟩
