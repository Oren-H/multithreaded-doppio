import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.M3c.Defeq
import ConLecheX86.M3b.Runs
import X86WP.Loop.Tactic
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.DefeqIface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Arm
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Arm

def HSlots (V : KView) : Prop :=
  ∀ fe st img hs, StoreImgOK2 st img → V.hOK fe st hs → hs.length = 4096 ∧
    ConLecheX86.Prove.F7.Arm.PinnedConst st fe .natZeroName (ConLecheX86.Prove.F7.Arm.slotH hs 70) ∧ ConLecheX86.Prove.F7.Arm.PinnedConst st fe .natSuccName (ConLecheX86.Prove.F7.Arm.slotH hs 71)

theorem HSlots.of_hOK {V : KView}
    (h : ∀ fe st hs, V.hOK fe st hs → hs.length = 4096 ∧ ConLecheX86.Prove.F7.Arm.PinnedConst st fe .natZeroName (ConLecheX86.Prove.F7.Arm.slotH hs 70) ∧
      ConLecheX86.Prove.F7.Arm.PinnedConst st fe .natSuccName (ConLecheX86.Prove.F7.Arm.slotH hs 71)) : HSlots V :=
  fun fe st _ hs _ hh => h fe st hs hh

/-! ## The ends of an `rmC` contract -/

variable {V : KView}

section Ends

variable [XHost]

/-- **A give-up** of an arm: the exit label, `r14` / `r15` as at the call, DF clear, `Kept`, the frame intact. -/
theorem rmC_end {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat} {x : KArgs V α}
    {A R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ R) :
    (rmC V sig m n).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, any_frame hm⟩

/-- **A return** of an arm: the model's run, the return registers, the new images, and the memory with the
return cell in front. -/
theorem rmC_ret {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat} {x : KArgs V α}
    {R : SepProp} {ra : Int64} {t st : MachineData} (v : β) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : m x.a x.fe x.e x.σ = .ok (v, σ') ∧ sig.res v σ' st.noMem ∧ KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧
      x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {w : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ w) ∗ ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗
      sig.xcells x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (rmC V sig m n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [rmC, BitVec.sub_zero, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (SepProp.pure_intro hres))))

/-- A return with the state, the images and the fuel unchanged. -/
theorem rmC_ret_same {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat} {x : KArgs V α}
    {R : SepProp} {ra : Int64} {t st : MachineData} (v : β)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hq : m x.a x.fe x.e x.σ = .ok (v, x.σ)) (hres : sig.res v x.σ st.noMem) (hrep : KRep V x.fe x.x x.σ)
    {w : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ w) ∗ ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
      sig.xcells x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (rmC V sig m n).Outcome 0 x R ra t ⟨st, ra⟩ :=
  rmC_ret v x.σ x.x x.φ hrsp hdf hsaved hkept
    ⟨hq, hres, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl x.x, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm

end Ends

/-! ## Model facts -/

/-- The header of a live expression node carries its tag (byte 0 of word `h`). -/
theorem tag_of_viewE {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : fld (hdrAt ws h) 0 8 = tagOf (.e v) := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F7.Arm.node_of_viewE hv
  have := (har.node h ent he).1.tag
  rwa [hn] at this

/-- The fields of a live expression node (words `h + 1 ..`). -/
theorem fields_of_viewE {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : FieldsOK2 ws h (.e v) := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F7.Arm.node_of_viewE hv
  have := (har.node h ent he).2
  rwa [hn] at this

/-- An expression node lies inside the arena: at least three words, below `top ≤ cap = |ws| ≤ 2^32`. -/
theorem span_of_viewE {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : 1 ≤ h ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F7.Arm.node_of_viewE hv
  obtain ⟨hs1, hs2⟩ := hok.wf.span h ent he
  have h3 : 3 ≤ ent.node.words := by
    rw [hn]; cases v <;> simp only [Node.words] <;> (try split) <;> omega
  have h1 := hok.wf.top_le; have h2 := hok.wf.cap_le; have h4 := hok.arena.len
  have hs2' : h + ent.node.words ≤ st.top := hs2
  refine ⟨hs1, ?_, ?_, ?_⟩ <;> omega

end ConLecheX86.F2.Prove.F7.Arm
