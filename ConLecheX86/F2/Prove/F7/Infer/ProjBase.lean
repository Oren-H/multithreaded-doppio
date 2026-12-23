import ConLecheX86.F2.Prove.F7.Infer.ProjModel
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Infer.ProjBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Proj
open_if_ns ConLecheX86.Prove.F7.Infer.Body.Proj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

/-! ## Loads inside a word list, by a fact the proof states (`RdAt`) -/

/-! ## Small facts -/

/-- The fields of a live expression node's words. -/
theorem fields_of_view {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : FieldsOK2 ws h (.e v) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have := (har.node h ent hn).2
  rw [he] at this; exact this

theorem tag_val' {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  exact ConLecheX86.Prove.Store.tagXu ht hlt

/-- A live expression node is not handle 0 and its three words lie inside the arena. -/
theorem live_facts' {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; cases e <;> simp only [Node.words] <;> (try split) <;> omega
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  refine ⟨?_, by omega, by omega, by omega⟩
  rintro rfl
  exact absurd hs.1 (by decide)

/-- A live expression node's units lie inside the arena. -/
theorem view_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    1 ≤ h ∧ h + (Node.e e).units ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  obtain ⟨-, -, h2, h3, -⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have := hok.wf2.cap_le
  rw [hok.arena.len] at h3 ⊢
  exact ⟨by omega, h3, this⟩

theorem view_spanW {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (w : Nat)
    (hw : (Node.e e).units = w) : 1 ≤ h ∧ h + w ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  rw [← hw]; exact view_span hok hv

/-! ## The reads of the arm, in the normaliser's form -/

/-! ## The stack slot of a call to a leaf, carved from the stack area -/

/-! ## Native calls (`d = 0`): `spine_len`, `spine_fill`, the three lookups -/

section Calls

variable [XHost]

theorem len_call {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "spine_len").toBitVec)
    (hlen : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    {st : Store} {img : StoreImg2} {e : Handle}
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗ F))
    (hback : memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗ F) ⊢ P)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hok : StoreImgOK2 st img) (hlive : (st.viewE? e).isSome) (hdi : s.regs.rdi.toBitVec.toNat = e)
    (hacc : RdOK s.regs.r15.toBitVec (4 * img.us.length)) (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hret : ∀ s' : MachineData, ∀ k h : Nat, Red.numArgsS st e 0 = some k → Red.appFnS st e = some h →
      s'.regs.rax.toBitVec.toNat = k → s'.regs.rdx.toBitVec.toNat = h → (st.viewE? h).isSome →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies P)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_callR' (x := (⟨st, img, e⟩ : ConLecheX86.F2.Prove.F5.Spine.SpArgs)) (F := F) (D := 8) htgt hlen
    (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ hstk
  · show P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((X86WP.Heap.pointsToWords32 (callEntry s 0).noMem.regs.r15.toBitVec img.us) ∗ F)
    rw [callEntry_r15]; exact hmem
  · exact ⟨hok, hlive, hdi⟩
  · intro s' hres
    obtain ⟨k, h, hk, hh, hax, hdx, hl⟩ := hres
    refine wpS_conseq (fun _ hm => SepProp.Satisfies.mono hback hm) ?_
    exact hret s' k h hk hh hax hdx hl
  · intro _ _ _ h; exact h.elim
  · show RdOK (callEntry s 0).noMem.regs.r15.toBitVec _
    rw [callEntry_r15]; exact hacc

theorem fill_call {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "spine_fill").toBitVec)
    (hfill : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    {st : Store} {img : StoreImg2} {e : Handle}
    {buf : BitVec 64} {k : Nat} {old : List (BitVec 32)}
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗ X86WP.Heap.pointsToWords32 buf old) ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hok : StoreImgOK2 st img) (hlive : (st.viewE? e).isSome) (hdi : s.regs.rdi.toBitVec.toNat = e)
    (hsi : s.regs.rsi.toBitVec = buf) (hdx : s.regs.rdx.toBitVec.toNat = k) (hk : Red.numArgsS st e 0 = some k)
    (hold : old.length = k) (hbuf : buf.toNat + 4 * k ≤ 2 ^ 64)
    (hacc : RdOK s.regs.r15.toBitVec (4 * img.us.length)) (hwr : WrOK buf (4 * k))
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS st e [] = some args →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗ X86WP.Heap.pointsToWords32 buf (args.map (BitVec.ofNat 32))) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_callR' (x := ({ st := st, img := img, e := e, buf := buf, k := k, old := old } :
      ConLecheX86.F2.Prove.F5.Spine.FillArgs))
    (F := F) (D := 8) htgt hfill (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ hstk
  · show P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (((X86WP.Heap.pointsToWords32 (callEntry s 0).noMem.regs.r15.toBitVec img.us) ∗ X86WP.Heap.pointsToWords32 buf old) ∗ F)
    rw [callEntry_r15]; exact hmem
  · exact ⟨hok, hlive, hdi, hsi, hdx, hk, hold, hbuf⟩
  · intro s' _ m hm
    obtain ⟨args, hargs, hm'⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.sat_open1 hm
    refine hret s' args hargs m ?_
    simp only at hm'
    exact hm'
  · intro _ _ _ h; exact h.elim
  · show RdOK (callEntry s 0).noMem.regs.r15.toBitVec _ ∧ _
    rw [callEntry_r15]; exact ⟨hacc, hwr⟩

theorem fp_call {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "env_find_proj").toBitVec)
    (hc : ConLecheX86.F2.Prove.Env.envFindProjC.Meets 0 (Kraken.Labels.label! "env_find_proj"))
    (x : ConLecheX86.F2.Prove.Env.FindArgs)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e) ∗ F))
    (hback : memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e) ∗ F) ⊢ P)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hok : StoreImgOK2 x.st x.img) (hrep : EnvRep x.st x.V x.img x.e) (hname : ∃ v, x.st.node? x.n = some (.n v))
    (hdi : s.regs.rdi.toBitVec.toNat = x.n) (hsi : s.regs.rsi.toBitVec.toNat = x.i)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ EnvAcc x.e)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hnone : x.V.findProjV x.st x.n x.i = none → ∀ s' : MachineData,
      s'.regs.rax.toBitVec = 0#64 → s'.regs.rdx.toBitVec = 0#64 → s'.regs.rcx.toBitVec = 0#64 →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies P))
    (hsome : ∀ en, x.V.findProjV x.st x.n x.i = some en → ∀ s' : MachineData,
      (∃ tb, x.V.findTableV x.st x.n = some tb ∧ x.i < tb.numFields ∧ en = tb.entryH x.i ∧
        TableAt x.e tb s'.regs.rax.toBitVec s'.regs.rdx.toBitVec s'.regs.rcx.toBitVec ∧
        ∃ o c, s'.regs.rdx.toBitVec = x.e.eb + BitVec.ofNat 64 (8 * o) ∧ CRecOK x.e.ews x.e.et o c ∧
          x.V.findV x.st x.n = some c) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies P)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_callR' (x := x) (F := F) (D := 8) htgt hc (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ hstk
  · show P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((StoreCells2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec x.img ∗
        EnvCells (callEntry s 0).noMem.regs.r14.toBitVec x.e) ∗ F)
    rw [callEntry_r15, callEntry_r14]; exact hmem
  · exact ⟨⟨hok, hrep, hname, hdi⟩, hsi⟩
  · intro s' hres
    refine wpS_conseq (M' := SepProp.Satisfies P) (fun _ hm => SepProp.Satisfies.mono ?_ hm) ?_
    · exact (show _ ⊢ P from by
        show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          ((StoreCells2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec x.img ∗
            EnvCells (callEntry s 0).noMem.regs.r14.toBitVec x.e) ∗ F) ⊢ P
        rw [callEntry_r15, callEntry_r14]; exact hback)
    have hres' : (match x.V.findProjV x.st x.n x.i with
      | none => s'.regs.rax.toBitVec = 0#64 ∧ s'.regs.rdx.toBitVec = 0#64 ∧ s'.regs.rcx.toBitVec = 0#64
      | some en => ∃ tb, x.V.findTableV x.st x.n = some tb ∧ x.i < tb.numFields ∧ en = tb.entryH x.i ∧
          TableAt x.e tb s'.regs.rax.toBitVec s'.regs.rdx.toBitVec s'.regs.rcx.toBitVec ∧
          ∃ o c, s'.regs.rdx.toBitVec = x.e.eb + BitVec.ofNat 64 (8 * o) ∧ CRecOK x.e.ews x.e.et o c ∧
            x.V.findV x.st x.n = some c) := hres
    cases hf : x.V.findProjV x.st x.n x.i with
    | none =>
      rw [hf] at hres'
      exact hnone hf s' hres'.1 hres'.2.1 hres'.2.2
    | some en =>
      rw [hf] at hres'
      exact hsome en hf s' hres'
  · intro _ _ _ h; exact h.elim
  · show StoreAcc2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec x.img ∧ _
    rw [callEntry_r15, callEntry_r14]; exact hacc

end Calls

section CallKc

variable [XHost] (V : KView)

theorem wpS_callKc {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : KSig β γ} {m : β → EnvV → Bool → RM γ} {n : Nat} {c : Contract (KArgs V β)}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : c.Meets 0 f)
    (hpre : ∀ a t, c.pre a t = (rmC V sig m n).pre a t)
    (hpost : ∀ a t t', c.post a t t' = (rmC V sig m n).post a t t')
    (hends : ∀ a t r t', c.ends a t r t' = (rmC V sig m n).ends a t r t')
    (hacc' : ∀ a t, c.acc a t = (rmC V sig m n).acc a t)
    (y : KArgs V β)
    (hmem : P ⊢ KAt V y y.x y.φ (sig.xcells y.a) s.regs.rsp.toBitVec F)
    (hargs : c.args y (callEntry s 0).noMem)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' (sig.xcells y.a) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf hargs ?_ ?_ ?_ ?_
  · rw [hpre]
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sig.xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [KAt]
    rw [hsplit]
    xent
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    rw [hpost] at hh1
    simp only [rmC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hext_pk⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hext_pk mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt, Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    rw [hends] at hg
    exact hend ra a' s' hg hm'
  · rw [hacc']
    refine ⟨hacc, hxacc, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end CallKc

/-- The fields of a live level-list node's words. -/
theorem fields_of_ls {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {us : List Handle}
    (hv : st.viewLs? h = some us) : FieldsOK2 ws h (.ls us) := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have := (har.node h ent hn).2
  rw [he] at this; exact this

set_option hygiene false in
/-- A jump to a give-up label `g` (`cl_reject`, `cl_decline`, `cl_exhausted`) closes the goal: `rmC.out_end`. -/
macro "xgive " g:term : tactic =>
  `(tactic| (xend; exact ConLecheX86.F2.Prove.F7.rmC.out_end _ $g h14 h15 (by first | rfl | exact hdf) hkept (end_any hm (by xent))))

section Proof

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The reduction state's cells, with the words the arm reads apart -/

/-- The store's cells besides the arena. -/
def SRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

/-- The reduction state's other cells. -/
def KRestP (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : SepProp :=
  SRest S x.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S x.tv ∗ ConLecheX86.Prove.F7.Infer.Body.Proj.ERest S x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells S B x.kept

theorem kcells_eq (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ ((S + 1248#64) ↦₆₄ x.env.eb) ∗
      (x.env.eb ↦₆₄* x.env.ews) ∗ KRestP W S B x := by
  show StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S x.tv ∗ EnvCells S x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells S B x.kept = _
  delta StoreCells2 KRestP SRest ConLecheX86.Prove.F7.Infer.Body.Proj.ERest EnvCells
  ac_rfl

theorem armMem_flat {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64} {t s : MachineData}
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64) (hS : s.regs.r14.toBitVec = y.S)
    (hB : s.regs.r15.toBitVec = y.B) :
    ArmMem W y R ra t ⊢ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us) ∗ ((s.regs.r14.toBitVec + 1248#64) ↦₆₄ y.x.env.eb) ∗
      (y.x.env.eb ↦₆₄* y.x.env.ews) ∗ KRestP W s.regs.r14.toBitVec s.regs.r15.toBitVec y.x ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗ ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
      ((s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat) ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗
      memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 40#64) 16 ∗ ConLecheX86.Prove.F7.Infer.Body.Proj.FrameTop ra t ∗ R := by
  delta ArmMem BFrame
  rw [kcells_eq, ← hrsp, ConLecheX86.Prove.F7.Infer.Body.Proj.locals_split, hS, hB]
  simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
  delta ConLecheX86.Prove.F7.Infer.Body.Proj.FrameTop
  xent

/-! ## The cut table: the arm's label and `infer_body__ret` -/

/-- The registers and facts at `infer_body__pmiss`. -/
def PmissPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (sn fi pe T : Nat)
    (x2 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ2 : RState) (φ2 : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbx.toBitVec.toNat = y.a.i ∧
    EntryOK W n y t ∧ σ2.store.viewE? y.a.i = some (.proj sn fi pe) ∧
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x2 σ2 ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x2 ∧
    φ2 ≤ y.φ ∧ (∃ v, σ2.store.node? T = some (.n v)) ∧ T < 2 ^ 32

/-- The memory at `infer_body__pmiss`: the locals, the image `x2` flat, the knot's words, the stack below, the
saved registers and return cell (`FrameTop`), the caller's frame `R`. -/
def PmissMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (T us : Nat)
    (w0 : BitVec 64) (x2 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ2 : Nat) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 T ∗ (s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 us ∗
    s.regs.rsp.toBitVec ↦₆₄ w0 ∗ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x2.img.us ∗
    (s.regs.r14.toBitVec + 1248#64) ↦₆₄ y.x.env.eb ∗ y.x.env.eb ↦₆₄* y.x.env.ews ∗
    KRestP W s.regs.r14.toBitVec s.regs.r15.toBitVec x2 ∗ (s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim ∗
    (s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 φ2 ∗
    (s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat ∗
    memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 40#64) 16 ∗ ConLecheX86.Prove.F7.Infer.Body.Proj.FrameTop ra t ∗ R

/-- The registers and facts at `infer_body__ptype`. -/
def PtypePre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (te b nk pe : Nat)
    (x4 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ4 : RState) (φ4 : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbx.toBitVec.toNat = y.a.i ∧
    s.regs.rbp.toBitVec.toNat = te ∧ s.regs.r13.toBitVec.toNat = b ∧ s.regs.r9.toBitVec.toNat = nk ∧
    EntryOK W n y t ∧ KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x4 σ4 ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x4 ∧
    KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x4 ∧ y.σ.store.Ext σ4.store ∧ φ4 ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ4.store y.x.img x4.img ∧
    (∃ sn fi, σ4.store.viewE? y.a.i = some (.proj sn fi pe)) ∧
    LiveE σ4.store te ∧ LiveE σ4.store b ∧ LiveE σ4.store pe ∧ Red.numArgsS σ4.store te 0 = some nk ∧
    (∀ targs, Red.appArgsAccS σ4.store te [] = some targs → ∀ v σ',
      (instListRevHF2 b (targs.toArray.push pe) : RM Handle) σ4 = .ok (v, σ') →
        bodyM L K n y.a y.fe y.e y.σ = .ok (v, σ'))

/-! ## The cut table: the arm's label, `infer_body__ptype`, `infer_body__pmiss` and `infer_body__ret` -/

def cuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (ConLecheX86.Prove.F7.Infer.Body.Proj.Cut (KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W))) where
  lab
    | .proj => "infer_body__proj"
    | .ptype .. => "infer_body__ptype"
    | .pmiss .. => "infer_body__pmiss"
    | .ret .. => "infer_body__ret"
  pre
    | .proj => fun s => ∃ sn i pe, ArmPre W n y t (.proj sn i pe) s
    | .ptype te b nk pe x4 σ4 φ4 => fun s => PtypePre L W K n y t te b nk pe x4 σ4 φ4 s
    | .pmiss sn fi pe T _ _ x2 σ2 φ2 => fun s => PmissPre W n y t sn fi pe T x2 σ2 φ2 s
    | .ret v σ' x' φ' => fun s => RetPre L W K n y t v σ' x' φ' s
  mem
    | .proj => fun _ => SepProp.Satisfies (ArmMem W y R ra t)
    | .ptype _ _ _ _ x4 _ φ4 => fun _ => SepProp.Satisfies (RetMem W y R ra t x4 φ4)
    | .pmiss _ _ _ T us w0 x2 _ φ2 => fun s => SepProp.Satisfies (PmissMem W y R ra t T us w0 x2 φ2 s)
    | .ret _ _ x' φ' => fun _ => SepProp.Satisfies (RetMem W y R ra t x' φ')
  meas
    | .proj => fun _ => 2
    | .ptype .. => fun _ => 1
    | .pmiss .. => fun _ => 0
    | .ret .. => fun _ => 0

theorem r_ret (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hret : RetGoal L W K n y R ra t) (v : Handle) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) :
    (cuts L W K n y R ra t).Region ((bodyC L W K n).Outcome 0 y R ra t) (.ret v σ' x' φ') := by
  intro s hpre m hmem
  exact (hret v σ' x' φ' s hpre m hmem).mono fun st h => Or.inl h

end Proof

end ConLecheX86.F2.Prove.F7.Infer.Body.Proj
