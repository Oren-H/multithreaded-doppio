import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.M3c.Defeq
import ConLecheX86.M3b.Runs
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLeche

namespace ConLecheX86.Prove.F7.Arm

/-- The handle in slot `j` of the H area. -/
abbrev slotH (hs : List (BitVec 32)) (j : Nat) : Nat := (hs.getD j 0#32).toNat

/-- `h` is the const node `const w []` of the well-known name `w` (the node bi_init pins). -/
def PinnedConst (st : Store) (fe : EnvV) (w : WkN) (h : Nat) : Prop :=
  ∃ n0, st.viewE? h = some (.const (fe.wk.get w) n0) ∧ st.viewLs? n0 = some []

def HSlots (V : KView) : Prop :=
  ∀ fe st img hs, StoreImgOK st img → V.hOK fe st hs → hs.length = 4096 ∧
    PinnedConst st fe .natZeroName (slotH hs 70) ∧ PinnedConst st fe .natSuccName (slotH hs 71)

theorem HSlots.of_hOK {V : KView}
    (h : ∀ fe st hs, V.hOK fe st hs → hs.length = 4096 ∧ PinnedConst st fe .natZeroName (slotH hs 70) ∧
      PinnedConst st fe .natSuccName (slotH hs 71)) : HSlots V :=
  fun fe st _ hs _ hh => h fe st hs hh

/-- An `Option Bool` answer in `rax`: 0 / 1 for `some false` / `some true`, 2 for `none`. -/
def obCode : Option Bool → Nat
  | some b => b.toNat
  | none => 2

def resOB (v : Option Bool) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = obCode v

theorem obCode_some (b : Bool) : obCode (some b) = b.toNat := rfl
theorem resOB_iff {v : Option Bool} {σ : RState} {s : MachineData} :
    resOB v σ s ↔ s.regs.rax.toBitVec.toNat = obCode v := Iff.rfl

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
      x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ)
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
    ⟨hq, hres, hrep, KGeom.refl x.x, Store.Ext.refl _, Nat.le_refl _⟩ hm

end Ends

/-! ## Model facts -/

/-- The node of a handle whose `viewE?` is some. -/
theorem node_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v := by
  unfold Store.viewE? Store.node? at hv
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent =>
    refine ⟨ent, rfl, ?_⟩
    simp only [hn, Option.map_some] at hv
    split at hv
    · rename_i w hw; cases hv; simpa using hw
    · cases hv

/-- The header of a live expression node carries its tag (byte 0 of word `h`). -/
theorem tag_of_viewE {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : fld (ws.getD h 0#64) 0 8 = tagOf (.e v) := by
  obtain ⟨ent, he, hn⟩ := node_of_viewE hv
  have := (har.node h ent he).1.tag
  rwa [hn] at this

/-- The fields of a live expression node (words `h + 1 ..`). -/
theorem fields_of_viewE {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : FieldsOK ws h (.e v) := by
  obtain ⟨ent, he, hn⟩ := node_of_viewE hv
  have := (har.node h ent he).2
  rwa [hn] at this

/-- An expression node lies inside the arena: at least three words, below `top ≤ cap = |ws| ≤ 2^32`. -/
theorem span_of_viewE {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : 1 ≤ h ∧ h + 3 ≤ img.ws.length ∧ img.ws.length ≤ 2 ^ 32 ∧ h < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := node_of_viewE hv
  obtain ⟨hs1, hs2⟩ := hok.wf.span h ent he
  have h3 : 3 ≤ ent.node.words := by
    rw [hn]; cases v <;> simp only [Node.words] <;> (try split) <;> omega
  have h1 := hok.wf.top_le; have h2 := hok.wf.cap_le; have h4 := hok.arena.len
  have hs2' : h + ent.node.words ≤ st.top := hs2
  refine ⟨hs1, ?_, ?_, ?_⟩ <;> omega

end ConLecheX86.Prove.F7.Arm
