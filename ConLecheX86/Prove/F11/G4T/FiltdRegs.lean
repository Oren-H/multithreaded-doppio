import ConLecheX86.Prove.F11.G4T.FiltdMem

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd

/-! ## (b) From a word's half to the number the contract names -/

/-- The same in the `ofNat` form `sig.regs` asks for. -/
theorem fdr_nf_ofNat {cs : List (CValH × Nat)} {cw : List (BitVec 64)} {j : Nat} {ct : CValH × Nat}
    (h : CsRep cs cw) (hj : cs[j]? = some ct) :
    BitVec.setWidth 64 (lo32 cw (3 * j + 1)) = BitVec.ofNat 64 ct.2 :=
  ofNat_setWidth64_of_toNat (csRep_nf h hj)

/-- The same in the `ofNat` form. -/
theorem fdr_ty_ofNat {e : NestCtorNf} {nw : List (BitVec 64)} (h : NfsOK e nw) :
    BitVec.setWidth 64 (lo32 nw 4) = BitVec.ofNat 64 e.ty :=
  ofNat_setWidth64_of_toNat h.ty

/-- **The SHAPE sum** `SH_NP + SH_K`, as `addq %rcx, %rdx` computes it: no wrap, because both halves together
are below `2 ^ 32`. -/
theorem fdr_shape_sum {p : BlockShape} {hdr : List (BitVec 64)} (hk : ShK p hdr) (hnp : ShNP p hdr)
    (h32 : p.nP + p.k < 2 ^ 32) :
    (BitVec.setWidth 64 (hi32 hdr 1) + BitVec.setWidth 64 (lo32 hdr 0)).toNat = p.nP + p.k := by
  have e1 : (BitVec.setWidth 64 (hi32 hdr 1)).toNat = p.nP := by
    rw [setWidth64_32_toNat]; exact shNP_val hnp
  have e2 : (BitVec.setWidth 64 (lo32 hdr 0)).toNat = p.k := by
    rw [setWidth64_32_toNat]; exact shK_val hk
  simp only [BitVec.toNat_add, e1, e2]
  omega

end ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd
