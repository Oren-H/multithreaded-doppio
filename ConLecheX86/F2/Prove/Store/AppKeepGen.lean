import ConLecheX86.F2.Prove.Store.AppKeep
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.GenFix0
import ConLecheX86.F2.Prove.Store.GenVar2
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

variable [XHost]

/-- **The post of a maker over T_GEN, with T_APP's limit and count kept.** -/
def GenMadeRPost2 (m : Option (Handle × Store)) (img : StoreImg2) (g : GenImg) (fw : List Nat) (p : Nat)
    (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ g' : GenImg,
    ⌜m = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ GenOKx st' g' ∧ PayloadOK2 st' img'.us ∧
      Grow2 img img' ∧ g'.base = g.base ∧ g'.lg = g.lg ∧
      (∀ w ∈ fw, Fresh02 img img' s.regs.rax.toBitVec.toNat w) ∧ Pad02 img img' p ∧ AppKeep img img'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g')

theorem GenMadeRPost2.weaken {m : Option (Handle × Store)} {img : StoreImg2} {g : GenImg} {fw : List Nat} {p : Nat}
    {t s : MachineData} : GenMadeRPost2 m img g fw p t s ⊢ GenMadePost2 m img g fw p t s := by
  unfold GenMadeRPost2 GenMadePost2
  refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun g' => ?_
  refine entails_trans ?_ (sepExists_intro st')
  refine entails_trans ?_ (sepExists_intro img')
  refine entails_trans ?_ (sepExists_intro g')
  exact pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ => pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- `GenMadeRPost2` reads the entry state only through `r14` and `r15`. -/
theorem GenMadeRPost2_congr {m : Option (Handle × Store)} {img : StoreImg2} {g : GenImg} {fw : List Nat} {p : Nat}
    {t t' u : MachineData} (h14 : t.regs.r14 = t'.regs.r14) (h15 : t.regs.r15 = t'.regs.r15) :
    GenMadeRPost2 m img g fw p t u = GenMadeRPost2 m img g fw p t' u := by
  unfold GenMadeRPost2; rw [h14, h15]

/-- A contract with another post. -/
abbrev withPost {α : Type} (c : Contract α) (p : α → MachineData → MachineData → SepProp) : Contract α := { c with post := p }

/-- **A contract follows from the one with a stronger post.** -/
theorem meets_weaken {α : Type} {c : Contract α} {p : α → MachineData → MachineData → SepProp} {d : Nat} {e : Int64}
    (h : (withPost c p).Meets d e) (hp : ∀ x t s, p x t s ⊢ c.post x t s) : c.Meets d e := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc _
  refine ⟨y, emp, by rw [sepConj_emp]; exact entails_refl _, hargs, hacc, fun s => ?_, fun s hs => hs, fun a s hs => hs⟩
  rw [sepConj_emp]; exact hp y t.noMem s

/-! ## The second contracts -/

/-- `st_gen_fix`, with T_APP kept. -/
def GenFix.genFixRC : Contract GenFix.Args := withPost GenFix.genFixC fun x t s =>
  GenMadeRPost2 (x.st.intern2 x.v) x.img x.g (freshW x.v) s.regs.rax.toBitVec.toNat t s

/-- `st_gen_fix0`, with T_APP kept. -/
def GenFix0.genFix0RC : Contract GenFix.Args := withPost GenFix0.genFix0C fun x t s =>
  GenMadeRPost2 (x.st.intern2 x.v) x.img x.g (freshW x.v) s.regs.rax.toBitVec.toNat t s

/-- `st_gen_var`, with T_APP kept. -/
def GenVar.genVarRC : Contract GenFix.Args := withPost GenVar.genVarC fun x t s =>
  GenMadeRPost2 (x.st.intern2 x.v) x.img x.g (freshW x.v) (placeU x.img.top x.v) t s

/-- `st_mk_const`, with T_APP kept. -/
def mkConstRC : Contract MkConst.Args := withPost MkConst.mkConstC fun x t s =>
  GenMadeRPost2 (x.st.mkConst2 x.n x.us) x.img x.g [2, 3] s.regs.rax.toBitVec.toNat t s

/-- `st_mk_nstr`, with T_APP kept. -/
def mkNStrRC : Contract MkNStr.Args := withPost MkNStr.mkNStrC fun x t s =>
  GenMadeRPost2 (x.st.mkNStr2 x.p x.s) x.img x.g [2] s.regs.rax.toBitVec.toNat t s

/-- `st_mk_nnum`, with T_APP kept. -/
def mkNNumRC : Contract MkNNum.Args := withPost MkNNum.mkNNumC fun x t s =>
  GenMadeRPost2 (x.st.mkNNum2 x.p x.k) x.img x.g [2] s.regs.rax.toBitVec.toNat t s

/-- `st_intern_str` on any bytes, with T_APP kept. -/
def internBytesRC : Contract InternBytes.Args := withPost InternBytes.internBytesC fun x t s =>
  GenMadeRPost2 (x.st.internBC2 x.b) x.img x.g [] (placeU x.img.top (bytesNode x.b)) t s ∗ (t.regs.rdi.toBitVec ↦ᵣ x.bs)

/-- `st_intern_str` on a string, with T_APP kept. -/
def internStrRC : Contract InternStr.Args := withPost InternStr.internStrC fun x t s =>
  GenMadeRPost2 (x.st.internSC2 x.x) x.img x.g [] (placeU x.img.top (.s x.x)) t s ∗ (t.regs.rdi.toBitVec ↦ᵣ x.bs)

end ConLecheX86.F2.Prove.Store
