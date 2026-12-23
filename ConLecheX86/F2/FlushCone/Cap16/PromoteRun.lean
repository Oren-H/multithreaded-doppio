import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (StackCells StackFit)

namespace ConLecheX86.F2.Prove.Cap16.Run
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

open_if_ns ConLecheX86.F2.Prove.Cap16

/-- `xnormt` and the hypothesis, or the hypothesis as it is. -/
macro "w128xn " h:term : tactic => `(tactic| first | (xnormt; exact $h) | exact $h)

/-! ## The model side of a run -/

/-- A run promoted one word further: the chain grows at its right end. -/
theorem PromotedList.snoc {sb : Nat} {src st0 st1 st2 : Store} {l l' : List Handle} {h h' : Handle}
    (hl : PromotedList sb src st0 st1 l l') (hw : PromotedW src st1 st2 sb h h') :
    PromotedList sb src st0 st2 (l ++ [h]) (l' ++ [h']) := by
  revert hw
  induction hl with
  | nil => intro hw; exact .cons hw .nil
  | cons hw0 _ ih => intro hw; exact .cons hw0 (ih hw)

/-- One word's promotion only grows the store. -/
theorem PromotedW.ext {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    ConLecheX86.Model.Store.Ext st st' := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; exact ConLecheX86.Model.Store.Ext.refl st
  · exact (hw.2 (Nat.le_of_not_lt hl)).ext

/-- One word's promotion keeps the store well formed. -/
theorem PromotedW.wf {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h')
    (hwf : st.WF2) :
    st'.WF2 := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; exact hwf
  · exact (hw.2 (Nat.le_of_not_lt hl)).wf

theorem PromotedW.keeps {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    KeepsBelow st st' sb := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; exact fun _ _ _ => rfl
  · exact (hw.2 (Nat.le_of_not_lt hl)).keeps

/-- A run's promotion only grows the store. -/
theorem PromotedList.ext {sb : Nat} {src st st' : Store} {l l' : List Handle}
    (hl : PromotedList sb src st st' l l') : ConLecheX86.Model.Store.Ext st st' := by
  induction hl with
  | nil => exact ConLecheX86.Model.Store.Ext.refl _
  | cons hw _ ih => exact (PromotedW.ext hw).trans ih

/-- The store's image only grows, twice. -/
theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c :=
  ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

theorem take_succ_of_drop {l : List (BitVec 32)} {i : Nat} {w : BitVec 32} {rest : List (BitVec 32)}
    (h : l.drop i = w :: rest) : l.take (i + 1) = l.take i ++ [w] := by
  have hw : l[i]? = some w := by rw [← List.head?_drop, h]; rfl
  rw [List.take_add_one, hw]
  rfl

/-- The words after the next one. -/
theorem drop_succ_of_drop {l : List (BitVec 32)} {i : Nat} {w : BitVec 32} {rest : List (BitVec 32)}
    (h : l.drop i = w :: rest) : l.drop (i + 1) = rest := by
  have := congrArg List.tail h
  rw [List.tail_drop] at this
  exact this

/-- A word left after the first `i < length` ones. -/
theorem drop_cons_of_lt {l : List (BitVec 32)} {i : Nat} (h : i < l.length) :
    ∃ w rest, l.drop i = w :: rest := by
  cases hd : l.drop i with
  | nil => rw [List.drop_eq_nil_iff] at hd; omega
  | cons w rest => exact ⟨w, rest, rfl⟩

/-! ## Memory -/

/-- The 8 bytes of a call's return slot, off the top of the stack area. -/
theorem area_top1 (lo r : BitVec 64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ memRegion (r - 8#64) 8 := by
  have hr := r.isLt
  have hA : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e : r.toNat - lo.toNat = ((r - 8#64).toNat - lo.toNat) + 8 := by omega
  rw [e, memRegion_split lo _ 8 (by omega)]
  have a0 : lo + BitVec.ofNat 64 ((r - 8#64).toNat - lo.toNat) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [a0]

theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

variable [XHost]

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-- The scratch facts of a run's cut, relative to the head `x`. -/
structure Inv2 {V : Tables2} (x : RunArgs V) (st : Store) (img : StoreImg2) : Prop where
  scr : ScratchOK x.src img.us x.sus
  agree : SrcAgree x.src st x.sb
  lim : img.limit = x.img.limit
  decl : st.decl = x.st.decl
  nw : ∀ (hh : Handle) (v : NodeN), st.node? hh = some (.n v) → x.st.node? hh = none →
    F2.Prove.Env.nw img.us hh = 0
  cache : ConLecheX86.F2.Flush.Promote.CacheZero2 st img.us x.st.top
  /-- the pads' tag bytes, LAST as in the callee posts. -/
  pads : ConLecheX86.Model.Store.PadsOK2 st img.us

omit [XHost] in
/-- At the head. -/
theorem Inv2.init {V : Tables2} {x : RunArgs V} (hscr : ScratchOK x.src x.img.us x.sus)
    (hag : SrcAgree x.src x.st x.sb) (hpz : ConLecheX86.Model.Store.PadsOK2 x.st x.img.us) : Inv2 x x.st x.img where
  scr := hscr
  agree := hag
  lim := rfl
  decl := rfl
  nw := fun hh v h1 h0 => by rw [h1] at h0; cases h0
  cache := ConLecheX86.F2.Prove.Cap16.GoLeafArms.cacheZero_refl x.st x.img.us
  pads := hpz

omit [XHost] in
/-- One callee further: its post's four facts, composed with the cut's. -/
theorem Inv2.step {V : Tables2} {x : RunArgs V} {st st1 : Store} {img img1 : StoreImg2}
    (hI : Inv2 x st img) (hok : StoreImgOK2 st img) (hok1 : StoreImgOK2 st1 img1) (hg : Grow2 img img1)
    (he : ConLecheX86.Model.Store.Ext st st1) (hscr : ScratchOK x.src img1.us x.sus)
    (hag : SrcAgree x.src st1 x.sb) (hd : st1.decl = st.decl)
    (hnw : ∀ (hh : Handle) (v : NodeN), st1.node? hh = some (.n v) → st.node? hh = none →
      F2.Prove.Env.nw img1.us hh = 0)
    (hwf : st.WF2) (hwf1 : st1.WF2) (hK : KeepsBelow st st1 x.sb)
    (hcache : ConLecheX86.F2.Flush.Promote.CacheZero2 st1 img1.us st.top)
    (hpz1 : ConLecheX86.Model.Store.PadsOK2 st1 img1.us) : Inv2 x st1 img1 where
  scr := hscr
  agree := hag
  lim := by rw [hok1.limit, he.cap, ← hok.limit, hI.lim]
  decl := hd.trans hI.decl
  nw := fun hh v h1 h0 => by
    cases hc : st.node? hh with
    | none => exact hnw hh v h1 hc
    | some e =>
      have h1' := he.node? hc
      rw [h1] at h1'
      have hcv : st.node? hh = some (.n v) := by rw [hc]; exact h1'.symm
      rw [F2.Prove.Env.nw_grow hok hg hcv]
      exact hI.nw hh v hcv h0
  cache := ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_trans hwf.toWF hok hg hwf1.toWF hK hI.cache hcache
  pads := hpz1

omit [XHost] in
/-- The limit word's bound at a cut. -/
theorem Inv2.lim_le {V : Tables2} {x : RunArgs V} {st : Store} {img : StoreImg2} (hI : Inv2 x st img)
    (h : x.img.limit ≤ x.sb) : img.limit ≤ x.sb := by
  rw [hI.lim]; exact h

/-- What every run's exit keeps of the loop head `t`. -/
abbrev RunOut (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

inductive LCut (V : Tables2)
  | loop (st : Store) (img : StoreImg2) (vi : V.Img) (done : List (BitVec 32))

abbrev LPre (V : Tables2) (x : RunArgs V) (t : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img)
    (done : List (BitVec 32)) (s : MachineData) : Prop :=
  RunOut t s ∧ s.regs.rbx.toBitVec = x.a + BitVec.ofNat 64 (4 * done.length) ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.hs.length - done.length) ∧ done.length ≤ x.hs.length ∧
    PromotedList x.sb x.src x.st st ((x.hs.take done.length).map (·.toNat)) (done.map (·.toNat)) ∧
    StoreImgOK2 st img ∧ V.ok st img vi ∧ V.acc t.regs.r14.toBitVec vi ∧ Grow2 x.img img ∧ st.WF2 ∧ LitResOK st x.lr ∧ Inv2 x st img ∧
    (runC V 8).args x t.noMem ∧ (runC V 8).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 0

def LMem (V : Tables2) (x : RunArgs V) (R : SepProp) (img : StoreImg2) (vi : V.Img) (done : List (BitVec 32))
    (s : MachineData) : SepProp :=
  x.toGoArgs.cells s.regs.r15.toBitVec s.regs.r14.toBitVec img vi s.regs.rsp.toBitVec ∗
    ((ConLecheX86.Prove.Store.pointsToWords32 x.a done ∗
      ConLecheX86.Prove.Store.pointsToWords32 s.regs.rbx.toBitVec (x.hs.drop done.length)) ∗ R)

def lcuts (V : Tables2) (x : RunArgs V) (R : SepProp) (t : MachineData) : Cuts (LCut V) where
  lab | .loop .. => "cap_promote_list__loop"
  pre | .loop st img vi done => fun s => LPre V x t st img vi done s
  mem | .loop _ img vi done => fun s => SepProp.Satisfies (LMem V x R img vi done s)
  meas | .loop _ _ _ done => fun _ => x.hs.length - done.length

omit [XHost] in
/-- `S_SCR_BASE`'s offset, as the text writes it. -/
theorem scr_off : BitVec.ofNat 64 O_SCR_BASE = 2048#64 := rfl

theorem wr_word {a : BitVec 64} {n i : Nat} (h : WrOK a (4 * n)) (hi : i < n) :
    WrOK (a + BitVec.ofNat 64 (4 * i)) 4 := h.sub (4 * i) 4 (by omega)

omit [XHost] in
/-- `ebp` one down (`subl $1, %ebp`), as a 64-bit register again. -/
theorem rbp_step {n m : Nat} (hm : m + 1 = n) (h2 : n < 2 ^ 32) {r : BitVec 64}
    (hr : r = BitVec.ofNat 64 n) :
    BitVec.setWidth 64 (BitVec.setWidth 32 r - 1#32) = BitVec.ofNat 64 m := by
  subst hr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- `rbx` one word on (`addq $4, %rbx`). -/
theorem rbx_step {a r : BitVec 64} {i : Nat} (hr : r = a + BitVec.ofNat 64 (4 * i)) :
    r + 4#64 = a + BitVec.ofNat 64 (4 * (i + 1)) := by
  subst hr
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The loop head's 8 bytes of stack carry `go`'s entry (its return cell; `go` asks no more). -/
theorem fit_call {lo lim r : BitVec 64} (h : StackFit lo lim r 8) : StackFit lo lim (r - 8#64) needGo := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  have := r.isLt
  simp only [needGo, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem sub8 {r : BitVec 64} (h : 8 ≤ r.toNat) : (r - 8#64).toNat = r.toNat - 8 := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- `area_top1` with the call rule's literal `8`. -/
theorem area_top (lo r : BitVec 64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 8).toNat - lo.toNat) ∗ memRegion (r - 8) 8 :=
  area_top1 lo r h

omit [XHost] in
/-- A promotion of a handle at or above the scratch base is a word's promotion. -/
theorem PromotedW.of_high {src st st' : Store} {sb h h' : Handle} (hge : sb ≤ h)
    (hp : Promoted src st st' sb h h') : PromotedW src st st' sb h h' :=
  ⟨fun hl => absurd hl (Nat.not_lt.mpr hge), fun _ => hp⟩

omit [XHost] in
/-- The four ghost values of `runC`'s post, given. -/
theorem sat_intro4 {α β γ δ : Type} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    {R : SepProp} {m : Mem 64} (a : α) (b : β) (c : γ) (d : δ) (hφ : φ a b c d)
    (hm : m ⊨ C a b c d ∗ R) :
    m ⊨ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ R := by
  obtain ⟨h, hh, hk⟩ := hm
  refine ⟨h, ?_, hk⟩
  simp only [sepExists_sepConj, holds_sepExists_iff]
  refine ⟨a, b, c, d, ?_⟩
  rw [sepConj_assoc, pure_sepConj]
  exact And.intro hφ hh

set_option maxHeartbeats 4000000 in
/-- **The list walk's loop head**: from the cut `done` (the words before `rbx` written), every run reaches
`cap_promote_list__out` with `runC`'s post, a give-up end of `go`, or the cut one word further. -/
theorem r_list {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_list k) (V : Tables2)
    (hgo : (goC V).Meets 0 (Kraken.Labels.label! "cap_promote_go"))
    (x : RunArgs V) (R : SepProp) (t : MachineData) (Q : MachineState → Prop)
    (hout : ∀ s : MachineData, RunOut t s →
      s.dmem ⊨ (runC V 8).post x t.noMem s.noMem ∗ R →
      Runs (Kraken.Labels.label! "cap_promote_list__out") s Q)
    (hend : ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.F1.GiveUpAt t a s →
      s.dmem ⊨ anyHeap ∗ R → Q ⟨s, a⟩)
    (st : Store) (img : StoreImg2) (vi : V.Img) (done : List (BitVec 32)) :
    (lcuts V x R t).Region Q (.loop st img vi done) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept⟩, hbx, hbp, hle, hpl, hok, hvok, hva, hgr, hwf, hlr, hI, hargs, hacc,
    hal⟩ := hpre
  obtain ⟨hok0, hvok0, hwf0, hsb, hlr0, hscr0, hsrc0, hlimsb, hlive0, hlen32, hfit, -⟩ := id hargs
  obtain ⟨hsa0, hva0, hwa, hSA, hscA⟩ := id hacc
  have hlo8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := hfit.2
  have hSA' : StackArea x.lo t.regs.rsp.toBitVec := hSA
  have hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img := StoreAcc2.of_geom hsa0 hgr.len hgr.tabs
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have h14' : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [h14]
  have h15' : s.regs.r15.toBitVec = t.regs.r15.toBitVec := by rw [h15]
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp']; exact hal
  have hr2048 : RdOK (s.regs.r14.toBitVec + 2048#64) 8 := by
    rw [h14']; exact RdOK.of_wr (hsa.1.sub 2048 8 (by omega))
  have hr8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := sub8 (by omega)
  rcases Nat.lt_or_ge done.length x.hs.length with hlt | hge
  · obtain ⟨w, rest, hdrop⟩ := drop_cons_of_lt hlt
    have hwb : WrOK s.regs.rbx.toBitVec 4 := by rw [hbx]; exact wr_word hwa hlt
    have hrb : RdOK s.regs.rbx.toBitVec 4 := RdOK.of_wr hwb
    have hnz : BitVec.setWidth 32 s.regs.rbp.toBitVec ≠ 0#32 := by
      rw [hbp]; intro h
      have h' := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
      omega
    have hwmem : w ∈ x.hs := List.mem_of_mem_drop (show w ∈ x.hs.drop done.length by rw [hdrop]; simp)
    have hw32 := w.isLt
    have hw64 : (BitVec.setWidth 64 w).toNat = w.toNat := by simp only [BitVec.toNat_setWidth]; omega
    have hrbp1 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec - 1#32) =
        BitVec.ofNat 64 (x.hs.length - (done.length + 1)) := rbp_step (by omega) (by omega) hbp
    have hrbx1 : s.regs.rbx.toBitVec + 4#64 = x.a + BitVec.ofNat 64 (4 * (done.length + 1)) := rbx_step hbx
    have htake := take_succ_of_drop hdrop
    have hdrop1 := drop_succ_of_drop hdrop
    simp only [LMem, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, hdrop, ConLecheX86.Prove.Store.pointsToWords32_cons]
    xrun hk
    ·
      have hb : (BitVec.setWidth 64 w).ult (BitVec.ofNat 64 x.sb) = false := by assumption
      have hsbw : x.sb ≤ w.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat] at hb
        omega
      have hlive : w.toNat < x.src.top ∧ (x.src.node? w.toNat).isSome := hlive0 w hwmem hsbw
      xcallHe hgo with ({ x.toGoArgs with st := st, img := img, vi := vi } : GoArgs V) (frame := F)
      case hd => omega
      case hmem =>
        simp only [goC, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hI.lim]
        rw [memRegion_zero, SepProp.emp_sepConj, area_top x.lo s.regs.rsp.toBitVec (by rw [hsp']; omega)]
        xent
      case hal => exact hal'
      case hdf => exact hdf
      case hargs =>
        simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hw64]
        refine ⟨hok, hvok, hwf, hsb, hlr, hI.scr, hI.agree, hI.lim_le hlimsb, by omega, hsbw, hlive.1, hlive.2,
          ?_, hI.pads⟩
        rw [hsp']; exact fit_call hfit
      case hacc =>
        simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hI.lim]
        rw [hsp', h14', h15']
        exact ⟨hsa, hva, hSA'.below hlo8, hscA⟩
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp']
        exact (hSA'.below hlo8).guard (by rw [hr8]; omega)
      case hend =>
        intro ra' a' s'' hends hm'
        have hg : ConLecheX86.Prove.F1.GiveUpAt t a' s'' :=
          ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by w128xn h14) (by w128xn h15)
            ⟨by w128xn hkept.1, by w128xn hkept.2.1, by w128xn hkept.2.2.1, by w128xn hkept.2.2.2⟩
        refine Runs.done (Or.inl (hend a' s'' hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s' hres
        refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
        obtain ⟨hP, hok1, hvok1, hva1, hgr1, hlr1, hscr1, hsrc1, hdecl1, hnw1, hcache1, hpz1⟩ := hφ
        have hI1 := Inv2.step hI hok hok1 hgr1 hP.ext hscr1 hsrc1 hdecl1 hnw1 hwf hP.wf hP.keeps hcache1 hpz1
        have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
          have h := hres; simp only [goC] at h; xnorm_at h; exact h
        have hP' : Promoted x.src st st1 x.sb w.toNat (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat := by
          have e1 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
            simp only [BitVec.toNat_setWidth]; omega
          rw [e1, ← hw64]; exact hP
        have hva1' : V.acc t.regs.r14.toBitVec vi1 := by rw [← h14']; exact hva1
        have hpl1 : PromotedList x.sb x.src x.st st1 ((x.hs.take (done.length + 1)).map (·.toNat))
            ((done ++ [BitVec.setWidth 32 s'.regs.rax.toBitVec]).map (·.toNat)) := by
          rw [htake, List.map_append, List.map_append]
          exact PromotedList.snoc hpl (PromotedW.of_high hsbw hP')
        simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hI.lim]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xcut (.loop st1 img1 vi1 (done ++ [BitVec.setWidth 32 s'.regs.rax.toBitVec]))
        · refine ⟨⟨hsp, h12, h13, h14, h15, rfl, hkept⟩, ?_, ?_, ?_, ?_, hok1, hvok1, hva1',
            grow_trans hgr hgr1, hP.wf, hlr1, hI1, hargs, hacc, hal⟩
          · simp only [List.length_append, List.length_singleton]; exact hrbx1
          · simp only [List.length_append, List.length_singleton]; exact hrbp1
          · simp only [List.length_append, List.length_singleton]; omega
          · simp only [List.length_append, List.length_singleton]; exact hpl1
        · simp only [LMem, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, List.length_append, List.length_singleton, hdrop1,
            ConLecheX86.Prove.Store.pointsToWords32_append, ConLecheX86.Prove.Store.pointsToWords32_cons,
            ConLecheX86.Prove.Store.pointsToWords32_nil, SepProp.sepConj_emp]
          rw [← hbx, area_top x.lo s.regs.rsp.toBitVec (by rw [hsp']; omega)]
          xnorm_at hm
          xsep hm
        · simp only [List.length_append, List.length_singleton]; omega
    ·
      have hb : (BitVec.setWidth 64 w).ult (BitVec.ofNat 64 x.sb) = true := by assumption
      have hwlt : w.toNat < x.sb := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hb
        omega
      xcut (.loop st img vi (done ++ [w]))
      · refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept⟩, ?_, ?_, ?_, ?_, hok, hvok, hva, hgr, hwf, hlr, hI, hargs, hacc,
          hal⟩
        · simp only [List.length_append, List.length_singleton]; exact hrbx1
        · simp only [List.length_append, List.length_singleton]; exact hrbp1
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton, htake, List.map_append]
          exact PromotedList.snoc hpl (PromotedW.of_low hwlt)
      · simp only [LMem, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, List.length_append, List.length_singleton, hdrop1,
          ConLecheX86.Prove.Store.pointsToWords32_append, ConLecheX86.Prove.Store.pointsToWords32_cons,
          ConLecheX86.Prove.Store.pointsToWords32_nil, SepProp.sepConj_emp]
        rw [← hbx]
        xnorm_at hm
        xsep hm
      · simp only [List.length_append, List.length_singleton]; omega
  · have hd0 : x.hs.drop done.length = [] := List.drop_eq_nil_of_le hge
    have hz : BitVec.setWidth 32 s.regs.rbp.toBitVec = 0#32 := by
      rw [hbp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have htk : x.hs.take done.length = x.hs := List.take_of_length_le hge
    simp only [LMem, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, hd0, ConLecheX86.Prove.Store.pointsToWords32_nil,
      SepProp.sepConj_emp]
    xrun hk stops ["cap_promote_list__out"]
    refine exit_runs (fun m hm => Runs.mono (hout _ ⟨hsp, h12, h13, h14, h15, hdf, hkept⟩ ?_)
      (fun _ h => Or.inl h))
    rw [htk] at hpl
    refine sat_intro4 st img vi done ⟨hpl, hok, hvok, hva, hgr, hlr, hI.scr, hI.agree, hI.decl, hI.nw, hI.cache, hI.pads⟩ ?_
    simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, MachineData.noMem]
    rw [← hsp', ← h14', ← h15']
    xnorm_at hm
    xsep hm

/-- **The list walk, from its loop head** (`cap_promote_list__loop`, entered with `rbx` at the words and
`ebp` their count): every run reaches `cap_promote_list__out` with `runC`'s post and the head's
registers, or one of `go`'s give-up ends. -/
theorem runList_runs {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_list k) (V : Tables2)
    (hgo : (goC V).Meets 0 (Kraken.Labels.label! "cap_promote_go"))
    (x : RunArgs V) (R : SepProp) (t : MachineData) (Q : MachineState → Prop)
    (hout : ∀ s : MachineData, RunOut t s →
      s.dmem ⊨ (runC V 8).post x t.noMem s.noMem ∗ R →
      Runs (Kraken.Labels.label! "cap_promote_list__out") s Q)
    (hend : ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.F1.GiveUpAt t a s →
      s.dmem ⊨ anyHeap ∗ R → Q ⟨s, a⟩)
    (hmem : t.dmem ⊨ (runC V 8).pre x t.noMem ∗ R)
    (hargs : (runC V 8).args x t.noMem) (hacc : (runC V 8).acc x t.noMem)
    (hbx : t.regs.rbx.toBitVec = x.a) (hbp : t.regs.rbp.toBitVec = BitVec.ofNat 64 x.hs.length)
    (hdf : t.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 0) :
    Runs (Kraken.Labels.label! "cap_promote_list__loop") t Q := by
  obtain ⟨hok0, hvok0, hwf0, -, hlr0, hscr0', hsrc0', -⟩ := id hargs
  have hpz0 : ConLecheX86.Model.Store.PadsOK2 x.st x.img.us := hargs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, hva0, -⟩ := id hacc
  refine (lcuts V x R t).runs_label
    (fun | .loop st img vi done => r_list hk V hgo x R t Q hout hend st img vi done)
    (.loop x.st x.img x.vi []) rfl ?_ ?_
  · show LPre V x t x.st x.img x.vi [] t
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, ?_, ?_, Nat.zero_le _, ?_, hok0, hvok0, hva0,
      Grow2.refl _, hwf0, hlr0, Inv2.init hscr0' hsrc0' hpz0, hargs, hacc, hal⟩
    · rw [hbx]; simp
    · simp only [List.length_nil, Nat.sub_zero]; exact hbp
    · simp only [List.length_nil, List.take_zero, List.map_nil]; exact .nil
  · show t.dmem ⊨ LMem V x R x.img x.vi [] t
    simp only [LMem, List.length_nil, List.drop_zero, ConLecheX86.Prove.Store.pointsToWords32_nil,
      SepProp.emp_sepConj]
    rw [hbx, ← sepConj_assoc]
    exact hmem

/-- What every indexed run keeps of its head `t`. -/
abbrev IOut (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The stack an indexed head asks for: the two pushes, the return cell, `kid`'s own. -/
def needIdx : Nat := 16 + 8 + needKid

abbrev IPre (V : Tables2) (x : RunArgs V) (t : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img)
    (done : List (BitVec 32)) (s : MachineData) : Prop :=
  IOut t s ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 done.length ∧ done.length ≤ x.hs.length ∧
    PromotedList x.sb x.src x.st st ((x.hs.take done.length).map (·.toNat)) (done.map (·.toNat)) ∧
    StoreImgOK2 st img ∧ V.ok st img vi ∧ V.acc t.regs.r14.toBitVec vi ∧ Grow2 x.img img ∧ st.WF2 ∧ LitResOK st x.lr ∧ Inv2 x st img ∧
    (runC V needIdx).args x t.noMem ∧ (runC V needIdx).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    t.regs.rbp.toBitVec = BitVec.ofNat 64 x.hs.length

def IMem (V : Tables2) (x : RunArgs V) (R : SepProp) (img : StoreImg2) (vi : V.Img) (done : List (BitVec 32))
    (s : MachineData) : SepProp :=
  x.toGoArgs.cells s.regs.r15.toBitVec s.regs.r14.toBitVec img vi s.regs.rsp.toBitVec ∗
    ((ConLecheX86.Prove.Store.pointsToWords32 x.a done ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.a + BitVec.ofNat 64 (4 * done.length))
        (x.hs.drop done.length)) ∗ R)

/-- The cut table of an indexed head at the label `l` with displacement `D`. -/
def icuts (V : Tables2) (l : String) (D : Nat) (x : RunArgs V) (R : SepProp) (t : MachineData) :
    Cuts (LCut V) where
  lab | .loop .. => l
  pre | .loop st img vi done => fun s =>
    IPre V x t st img vi done s ∧ t.regs.rbx.toBitVec + BitVec.ofNat 64 D = x.a
  mem | .loop _ img vi done => fun s => SepProp.Satisfies (IMem V x R img vi done s)
  meas | .loop _ _ _ done => fun _ => x.hs.length - done.length

/-- The bytes `n` below a stack area's top may be written. -/
theorem stack_wr {lo r : BitVec 64} {n : Nat} (h : StackArea lo r) (hn : lo.toNat + n ≤ r.toNat) :
    WrOK (r - BitVec.ofNat 64 n) n := by
  obtain ⟨h1, h2, hw⟩ := h
  have e : r - BitVec.ofNat 64 n = lo + BitVec.ofNat 64 (r.toNat - n - lo.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := r.isLt; have := lo.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact hw.sub _ n (by omega)

omit [XHost] in
theorem subN {r : BitVec 64} {n : Nat} (h : n ≤ r.toNat) : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The callee's stack pointer of an indexed head: two pushes, then the call's return cell. -/
theorem sub16_8 (r : BitVec 64) : r - 16#64 - 8 = r - 24#64 := by bv_omega

omit [XHost] in
theorem sub16_8n {r : BitVec 64} (h : 24 ≤ r.toNat) : (r - 16#64 - 8).toNat = r.toNat - 24 := by
  rw [sub16_8]; exact subN h

omit [XHost] in
/-- The three 8-byte cells below an indexed head's stack pointer. -/
theorem region24 (r : BitVec 64) :
    memRegion (r - 24#64) 24 =
      memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  have e1 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e2 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have h1 : memRegion (r - 24#64) 24 =
      memRegion (r - 24#64) 8 ∗ memRegion (r - 24#64 + BitVec.ofNat 64 8) 16 :=
    memRegion_split (r - 24#64) 8 16 (by decide)
  have h2 : memRegion (r - 16#64) 16 =
      memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 + BitVec.ofNat 64 8) 8 :=
    memRegion_split (r - 16#64) 8 8 (by decide)
  rw [h1, e1, h2, e2]

omit [XHost] in
/-- `kid`'s entry, 24 bytes below the head: `kid` asks no stack of its own. -/
theorem fit_kid {lo lim r : BitVec 64} (h : StackFit lo lim r needIdx) :
    StackFit lo lim (r - 16#64 - 8) needKid := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  simp only [needIdx, needKid] at h2 ⊢
  rw [sub16_8n (by omega)]
  omega

omit [XHost] in
theorem add8_4 (a : BitVec 64) : a + 8#64 + 4#64 = a + 12#64 := by rw [BitVec.add_assoc]; rfl

omit [XHost] in
theorem add1_ofNat (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
/-- **`cap_promote_fire__lev`, the region**: from the cut `done`, every run reaches `cap_promote_fire__pins`
with `runC`'s post, a give-up end of `kid`, or the cut one word further. -/
theorem r_lev {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_fire k) (V : Tables2)
    (hkid : (kidC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : RunArgs V) (R : SepProp) (t : MachineData) (Q : MachineState → Prop)
    (hout : ∀ s : MachineData, IOut t s → s.regs.r12.toBitVec = BitVec.ofNat 64 x.hs.length →
      s.dmem ⊨ (runC V needIdx).post x t.noMem s.noMem ∗ R →
      Runs (Kraken.Labels.label! "cap_promote_fire__pins") s Q)
    (hend : ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.F1.GiveUpAt t a s →
      s.dmem ⊨ anyHeap ∗ R → Q ⟨s, a⟩)
    (st : Store) (img : StoreImg2) (vi : V.Img) (done : List (BitVec 32)) :
    (icuts V "cap_promote_fire__lev" 8 x R t).Region Q (.loop st img vi done) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx0, hbp0, h13, h14, h15, hdf, hkept⟩, hi, hle, hpl, hok, hvok, hva, hgr, hwf, hlr, hI, hargs, hacc,
    hal, hbp⟩, hD⟩ := hpre
  obtain ⟨hok0, hvok0, hwf0, hsb, hlr0, hscr0, hsrc0, hlimsb, hlive0, hlen32, hfit, -⟩ := id hargs
  obtain ⟨hsa0, hva0, hwa, hSA, hscA⟩ := id hacc
  have hlo24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := hfit.2
  have hSA' : StackArea x.lo t.regs.rsp.toBitVec := hSA
  have hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img := StoreAcc2.of_geom hsa0 hgr.len hgr.tabs
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hbx' : s.regs.rbx.toBitVec = t.regs.rbx.toBitVec := by rw [hbx0]
  have hbp' : s.regs.rbp.toBitVec = BitVec.ofNat 64 x.hs.length := by rw [hbp0]; exact hbp
  have h14' : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [h14]
  have h15' : s.regs.r15.toBitVec = t.regs.r15.toBitVec := by rw [h15]
  rcases Nat.lt_or_ge done.length x.hs.length with hlt | hge
  · obtain ⟨w, rest, hdrop⟩ := drop_cons_of_lt hlt
    have hult : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = true := by
      rw [hi, hbp']; simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
    have haddr : x.a + BitVec.ofNat 64 (4 * done.length) =
        s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 + 8#64 := by
      rw [hbx', hi, ← hD]; bv_omega
    have hwb : WrOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 + 8#64) 4 := by
      rw [← haddr]; exact wr_word hwa hlt
    have hrb : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 + 8#64) 4 := RdOK.of_wr hwb
    have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hsp']; exact stack_wr hSA' (by omega)
    have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 16 := by rw [hsp']; exact stack_wr hSA' (by omega)
    have hr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr hw8
    have hr16 : RdOK (s.regs.rsp.toBitVec - 16#64) 16 := RdOK.of_wr hw16
    have h24 : 24 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp']; omega
    have hwmem : w ∈ x.hs := List.mem_of_mem_drop (show w ∈ x.hs.drop done.length by rw [hdrop]; simp)
    have hw32 := w.isLt
    have hw64 : (BitVec.setWidth 64 w).toNat = w.toNat := by simp only [BitVec.toNat_setWidth]; omega
    have hi1 : s.regs.r12.toBitVec + 1#64 = BitVec.ofNat 64 (done.length + 1) := by rw [hi]; exact add1_ofNat _
    have htake := take_succ_of_drop hdrop
    have hdrop1 := drop_succ_of_drop hdrop
    simp only [IMem, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, hdrop, ConLecheX86.Prove.Store.pointsToWords32_cons]
    rw [haddr, memRegion_split_below (n := 24) (by rw [hsp']; omega)]
    xrun hk stops ["cap_promote_fire__pins"]
    ·
      have hb : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = false := by assumption
      rw [hult] at hb
      exact Bool.noConfusion hb
    ·
      xcallHe hkid with ({ x.toGoArgs with st := st, img := img, vi := vi } : GoArgs V) (frame := F)
      case hd => omega
      case hmem =>
        simp only [kidC, goC, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64, hI.lim]
        rw [memRegion_zero, SepProp.emp_sepConj, sub16_8, subN (r := s.regs.rsp.toBitVec) (n := 24) h24]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 16#64).toNat % 16 = 0
        rw [subN (by omega), hsp']; omega
      case hdf => exact hdf
      case hargs =>
        simp only [kidC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hw64]
        refine ⟨hok, hvok, hwf, hsb, hlr, hI.scr, hI.agree, hI.lim_le hlimsb, by omega,
          fun hsbw => hlive0 w hwmem hsbw, ?_, hI.pads⟩
        rw [hsp']; exact fit_kid hfit
      case hacc =>
        simp only [kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hI.lim]
        rw [hsp', h14', h15', sub16_8]
        exact ⟨hsa, hva, hSA'.below hlo24, hscA⟩
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp', sub16_8]
        exact (hSA'.below hlo24).guard (by rw [subN (by omega)]; omega)
      case hend =>
        intro ra' a' s'' hends hm'
        have hg : ConLecheX86.Prove.F1.GiveUpAt t a' s'' :=
          ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by w128xn h14) (by w128xn h15)
            ⟨by w128xn hkept.1, by w128xn hkept.2.1, by w128xn hkept.2.2.1, by w128xn hkept.2.2.2⟩
        refine Runs.done (Or.inl (hend a' s'' hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s' hres
        refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
        obtain ⟨hP, hok1, hvok1, hva1, hgr1, hlr1, hscr1, hsrc1, hdecl1, hnw1, hcache1, hpz1⟩ := hφ
        have hI1 := Inv2.step hI hok hok1 hgr1 (PromotedW.ext hP) hscr1 hsrc1 hdecl1 hnw1 hwf
          (PromotedW.wf hP hwf) (PromotedW.keeps hP) hcache1 hpz1
        have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
          have h := hres; simp only [kidC, goC] at h; xnorm_at h; exact h
        have hP' : PromotedW x.src st st1 x.sb w.toNat (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat := by
          have e1 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
            simp only [BitVec.toNat_setWidth]; omega
          rw [e1, ← hw64]; exact hP
        have hva1' : V.acc t.regs.r14.toBitVec vi1 := by rw [← h14']; exact hva1
        have hpl1 : PromotedList x.sb x.src x.st st1 ((x.hs.take (done.length + 1)).map (·.toNat))
            ((done ++ [BitVec.setWidth 32 s'.regs.rax.toBitVec]).map (·.toNat)) := by
          rw [htake, List.map_append, List.map_append]
          exact PromotedList.snoc hpl hP'
        simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hI.lim]
        rw [memRegion_zero, SepProp.emp_sepConj, sub16_8, subN (r := s.regs.rsp.toBitVec) (n := 24) h24]
        xrun hk
        xcut (.loop st1 img1 vi1 (done ++ [BitVec.setWidth 32 s'.regs.rax.toBitVec]))
        · refine ⟨⟨⟨?_, hbx0, hbp0, h13, h14, h15, rfl, hkept⟩, ?_, ?_, ?_, hok1, hvok1, hva1',
            grow_trans hgr hgr1, PromotedW.wf hP hwf, hlr1, hI1, hargs, hacc, hal, hbp⟩, hD⟩
          · first | exact hsp | (apply UInt64.toBitVec_inj.mp; rw [hsp']; bv_omega)
          · simp only [List.length_append, List.length_singleton]; exact hi1
          · simp only [List.length_append, List.length_singleton]; omega
          · simp only [List.length_append, List.length_singleton]; exact hpl1
        · simp only [IMem, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, List.length_append, List.length_singleton, hdrop1,
            ConLecheX86.Prove.Store.pointsToWords32_append, ConLecheX86.Prove.Store.pointsToWords32_cons,
            ConLecheX86.Prove.Store.pointsToWords32_nil, SepProp.sepConj_emp]
          rw [← rbx_step (a := x.a) (i := done.length) rfl, haddr]
          rw [memRegion_split_below (n := 24) (by rw [hsp']; omega), region24, add8_4]
          xnorm_at hm
          xsep hm
        · simp only [List.length_append, List.length_singleton]; omega
  · have hult : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = false := by
      rw [hi, hbp']; simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat]; omega
    have hd0 : x.hs.drop done.length = [] := List.drop_eq_nil_of_le hge
    have htk : x.hs.take done.length = x.hs := List.take_of_length_le hge
    have hdl : done.length = x.hs.length := by omega
    simp only [IMem, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, hd0, ConLecheX86.Prove.Store.pointsToWords32_nil,
      SepProp.sepConj_emp]
    xrun hk stops ["cap_promote_fire__pins"]
    · refine exit_runs (fun m hm => Runs.mono
        (hout _ ⟨hsp, hbx0, hbp0, h13, h14, h15, hdf, hkept⟩ (by rw [← hdl]; exact hi) ?_)
        (fun _ h => Or.inl h))
      rw [htk] at hpl
      refine sat_intro4 st img vi done ⟨hpl, hok, hvok, hva, hgr, hlr, hI.scr, hI.agree, hI.decl, hI.nw, hI.cache, hI.pads⟩ ?_
      simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, MachineData.noMem]
      rw [← hsp', ← h14', ← h15']
      xnorm_at hm
      xsep hm
    · have hb : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = true := by assumption
      rw [hult] at hb
      exact Bool.noConfusion hb

/-- **The fire level walk, from its loop head** (`cap_promote_fire__lev`, entered with `rbx + 8` at the words,
`rbp` their count and `r12 = 0`): every run reaches `cap_promote_fire__pins` with `runC`'s post, `r12` at the
count and the head's other registers, or one of `kid`'s give-up ends. -/
theorem runLev_runs {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_fire k) (V : Tables2)
    (hkid : (kidC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : RunArgs V) (R : SepProp) (t : MachineData) (Q : MachineState → Prop)
    (hout : ∀ s : MachineData, IOut t s → s.regs.r12.toBitVec = BitVec.ofNat 64 x.hs.length →
      s.dmem ⊨ (runC V needIdx).post x t.noMem s.noMem ∗ R →
      Runs (Kraken.Labels.label! "cap_promote_fire__pins") s Q)
    (hend : ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.F1.GiveUpAt t a s →
      s.dmem ⊨ anyHeap ∗ R → Q ⟨s, a⟩)
    (hmem : t.dmem ⊨ (runC V needIdx).pre x t.noMem ∗ R)
    (hargs : (runC V needIdx).args x t.noMem) (hacc : (runC V needIdx).acc x t.noMem)
    (hD : t.regs.rbx.toBitVec + BitVec.ofNat 64 8 = x.a)
    (hbp : t.regs.rbp.toBitVec = BitVec.ofNat 64 x.hs.length) (h12 : t.regs.r12.toBitVec = 0#64)
    (hdf : t.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 0) :
    Runs (Kraken.Labels.label! "cap_promote_fire__lev") t Q := by
  obtain ⟨hok0, hvok0, hwf0, -, hlr0, hscr0', hsrc0', -⟩ := id hargs
  have hpz0 : ConLecheX86.Model.Store.PadsOK2 x.st x.img.us := hargs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, hva0, -⟩ := id hacc
  refine (icuts V "cap_promote_fire__lev" 8 x R t).runs_label
    (fun | .loop st img vi done => r_lev hk V hkid x R t Q hout hend st img vi done)
    (.loop x.st x.img x.vi []) rfl ?_ ?_
  · show IPre V x t x.st x.img x.vi [] t ∧ t.regs.rbx.toBitVec + BitVec.ofNat 64 8 = x.a
    refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, h12, Nat.zero_le _, ?_, hok0, hvok0,
      hva0, Grow2.refl _, hwf0, hlr0, Inv2.init hscr0' hsrc0' hpz0, hargs, hacc, hal, hbp⟩, hD⟩
    simp only [List.length_nil, List.take_zero, List.map_nil]; exact .nil
  · show t.dmem ⊨ IMem V x R x.img x.vi [] t
    have e0 : x.a + BitVec.ofNat 64 (4 * 0) = x.a := by simp
    simp only [IMem, List.length_nil, e0, List.drop_zero, ConLecheX86.Prove.Store.pointsToWords32_nil,
      SepProp.emp_sepConj]
    rw [← sepConj_assoc]
    exact hmem
set_option maxHeartbeats 1000000 in
/-- **`cap_promote_fire__pin`, the region**: from the cut `done`, every run reaches `cap_promote_fire__out`
with `runC`'s post, a give-up end of `kid`, or the cut one word further. -/
theorem r_pin {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_fire k) (V : Tables2)
    (hkid : (kidC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : RunArgs V) (R : SepProp) (t : MachineData) (Q : MachineState → Prop)
    (hout : ∀ s : MachineData, IOut t s → s.regs.r12.toBitVec = BitVec.ofNat 64 x.hs.length →
      s.dmem ⊨ (runC V needIdx).post x t.noMem s.noMem ∗ R →
      Runs (Kraken.Labels.label! "cap_promote_fire__out") s Q)
    (hend : ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.F1.GiveUpAt t a s →
      s.dmem ⊨ anyHeap ∗ R → Q ⟨s, a⟩)
    (st : Store) (img : StoreImg2) (vi : V.Img) (done : List (BitVec 32)) :
    (icuts V "cap_promote_fire__pin" 0 x R t).Region Q (.loop st img vi done) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx0, hbp0, h13, h14, h15, hdf, hkept⟩, hi, hle, hpl, hok, hvok, hva, hgr, hwf, hlr, hI, hargs, hacc,
    hal, hbp⟩, hD⟩ := hpre
  obtain ⟨hok0, hvok0, hwf0, hsb, hlr0, hscr0, hsrc0, hlimsb, hlive0, hlen32, hfit, -⟩ := id hargs
  obtain ⟨hsa0, hva0, hwa, hSA, hscA⟩ := id hacc
  have hlo24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := hfit.2
  have hSA' : StackArea x.lo t.regs.rsp.toBitVec := hSA
  have hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img := StoreAcc2.of_geom hsa0 hgr.len hgr.tabs
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hbx' : s.regs.rbx.toBitVec = t.regs.rbx.toBitVec := by rw [hbx0]
  have hbp' : s.regs.rbp.toBitVec = BitVec.ofNat 64 x.hs.length := by rw [hbp0]; exact hbp
  have h14' : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [h14]
  have h15' : s.regs.r15.toBitVec = t.regs.r15.toBitVec := by rw [h15]
  rcases Nat.lt_or_ge done.length x.hs.length with hlt | hge
  · obtain ⟨w, rest, hdrop⟩ := drop_cons_of_lt hlt
    have hult : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = true := by
      rw [hi, hbp']; simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
    have haddr : x.a + BitVec.ofNat 64 (4 * done.length) =
        s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 := by
      rw [hbx', hi, ← hD]; bv_omega
    have hwb : WrOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64) 4 := by
      rw [← haddr]; exact wr_word hwa hlt
    have hrb : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64) 4 := RdOK.of_wr hwb
    have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hsp']; exact stack_wr hSA' (by omega)
    have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 16 := by rw [hsp']; exact stack_wr hSA' (by omega)
    have hr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr hw8
    have hr16 : RdOK (s.regs.rsp.toBitVec - 16#64) 16 := RdOK.of_wr hw16
    have h24 : 24 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp']; omega
    have hwmem : w ∈ x.hs := List.mem_of_mem_drop (show w ∈ x.hs.drop done.length by rw [hdrop]; simp)
    have hw32 := w.isLt
    have hw64 : (BitVec.setWidth 64 w).toNat = w.toNat := by simp only [BitVec.toNat_setWidth]; omega
    have hi1 : s.regs.r12.toBitVec + 1#64 = BitVec.ofNat 64 (done.length + 1) := by rw [hi]; exact add1_ofNat _
    have htake := take_succ_of_drop hdrop
    have hdrop1 := drop_succ_of_drop hdrop
    simp only [IMem, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, hdrop, ConLecheX86.Prove.Store.pointsToWords32_cons]
    rw [haddr, memRegion_split_below (n := 24) (by rw [hsp']; omega)]
    xrun hk stops ["cap_promote_fire__out"]
    ·
      have hb : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = false := by assumption
      rw [hult] at hb
      exact Bool.noConfusion hb
    ·
      xcallHe hkid with ({ x.toGoArgs with st := st, img := img, vi := vi } : GoArgs V) (frame := F)
      case hd => omega
      case hmem =>
        simp only [kidC, goC, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64, hI.lim]
        rw [memRegion_zero, SepProp.emp_sepConj, sub16_8, subN (r := s.regs.rsp.toBitVec) (n := 24) h24]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 16#64).toNat % 16 = 0
        rw [subN (by omega), hsp']; omega
      case hdf => exact hdf
      case hargs =>
        simp only [kidC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hw64]
        refine ⟨hok, hvok, hwf, hsb, hlr, hI.scr, hI.agree, hI.lim_le hlimsb, by omega,
          fun hsbw => hlive0 w hwmem hsbw, ?_, hI.pads⟩
        rw [hsp']; exact fit_kid hfit
      case hacc =>
        simp only [kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hI.lim]
        rw [hsp', h14', h15', sub16_8]
        exact ⟨hsa, hva, hSA'.below hlo24, hscA⟩
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp', sub16_8]
        exact (hSA'.below hlo24).guard (by rw [subN (by omega)]; omega)
      case hend =>
        intro ra' a' s'' hends hm'
        have hg : ConLecheX86.Prove.F1.GiveUpAt t a' s'' :=
          ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by w128xn h14) (by w128xn h15)
            ⟨by w128xn hkept.1, by w128xn hkept.2.1, by w128xn hkept.2.2.1, by w128xn hkept.2.2.2⟩
        refine Runs.done (Or.inl (hend a' s'' hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s' hres
        refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
        obtain ⟨hP, hok1, hvok1, hva1, hgr1, hlr1, hscr1, hsrc1, hdecl1, hnw1, hcache1, hpz1⟩ := hφ
        have hI1 := Inv2.step hI hok hok1 hgr1 (PromotedW.ext hP) hscr1 hsrc1 hdecl1 hnw1 hwf
          (PromotedW.wf hP hwf) (PromotedW.keeps hP) hcache1 hpz1
        have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
          have h := hres; simp only [kidC, goC] at h; xnorm_at h; exact h
        have hP' : PromotedW x.src st st1 x.sb w.toNat (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat := by
          have e1 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
            simp only [BitVec.toNat_setWidth]; omega
          rw [e1, ← hw64]; exact hP
        have hva1' : V.acc t.regs.r14.toBitVec vi1 := by rw [← h14']; exact hva1
        have hpl1 : PromotedList x.sb x.src x.st st1 ((x.hs.take (done.length + 1)).map (·.toNat))
            ((done ++ [BitVec.setWidth 32 s'.regs.rax.toBitVec]).map (·.toNat)) := by
          rw [htake, List.map_append, List.map_append]
          exact PromotedList.snoc hpl hP'
        simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hI.lim]
        rw [memRegion_zero, SepProp.emp_sepConj, sub16_8, subN (r := s.regs.rsp.toBitVec) (n := 24) h24]
        xrun hk
        xcut (.loop st1 img1 vi1 (done ++ [BitVec.setWidth 32 s'.regs.rax.toBitVec]))
        · refine ⟨⟨⟨?_, hbx0, hbp0, h13, h14, h15, rfl, hkept⟩, ?_, ?_, ?_, hok1, hvok1, hva1',
            grow_trans hgr hgr1, PromotedW.wf hP hwf, hlr1, hI1, hargs, hacc, hal, hbp⟩, by simpa using hD⟩
          · first | exact hsp | (apply UInt64.toBitVec_inj.mp; rw [hsp']; bv_omega)
          · simp only [List.length_append, List.length_singleton]; exact hi1
          · simp only [List.length_append, List.length_singleton]; omega
          · simp only [List.length_append, List.length_singleton]; exact hpl1
        · simp only [IMem, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, List.length_append, List.length_singleton, hdrop1,
            ConLecheX86.Prove.Store.pointsToWords32_append, ConLecheX86.Prove.Store.pointsToWords32_cons,
            ConLecheX86.Prove.Store.pointsToWords32_nil, SepProp.sepConj_emp]
          rw [← rbx_step (a := x.a) (i := done.length) rfl, haddr]
          rw [memRegion_split_below (n := 24) (by rw [hsp']; omega), region24]
          xnorm_at hm
          xsep hm
        · simp only [List.length_append, List.length_singleton]; omega
  · have hult : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = false := by
      rw [hi, hbp']; simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat]; omega
    have hd0 : x.hs.drop done.length = [] := List.drop_eq_nil_of_le hge
    have htk : x.hs.take done.length = x.hs := List.take_of_length_le hge
    have hdl : done.length = x.hs.length := by omega
    simp only [IMem, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, hd0, ConLecheX86.Prove.Store.pointsToWords32_nil,
      SepProp.sepConj_emp]
    xrun hk stops ["cap_promote_fire__out"]
    · refine exit_runs (fun m hm => Runs.mono
        (hout _ ⟨hsp, hbx0, hbp0, h13, h14, h15, hdf, hkept⟩ (by rw [← hdl]; exact hi) ?_)
        (fun _ h => Or.inl h))
      rw [htk] at hpl
      refine sat_intro4 st img vi done ⟨hpl, hok, hvok, hva, hgr, hlr, hI.scr, hI.agree, hI.decl, hI.nw, hI.cache, hI.pads⟩ ?_
      simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, scr_off, MachineData.noMem]
      rw [← hsp', ← h14', ← h15']
      xnorm_at hm
      xsep hm
    · have hb : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = true := by assumption
      rw [hult] at hb
      exact Bool.noConfusion hb

/-- **The fire pin walk, from its loop head** (`cap_promote_fire__pin`, entered with `rbx` at the words,
`rbp` their count and `r12 = 0`): every run reaches `cap_promote_fire__out` with `runC`'s post, `r12` at the
count and the head's other registers, or one of `kid`'s give-up ends. -/
theorem runPin_runs {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_fire k) (V : Tables2)
    (hkid : (kidC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : RunArgs V) (R : SepProp) (t : MachineData) (Q : MachineState → Prop)
    (hout : ∀ s : MachineData, IOut t s → s.regs.r12.toBitVec = BitVec.ofNat 64 x.hs.length →
      s.dmem ⊨ (runC V needIdx).post x t.noMem s.noMem ∗ R →
      Runs (Kraken.Labels.label! "cap_promote_fire__out") s Q)
    (hend : ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.F1.GiveUpAt t a s →
      s.dmem ⊨ anyHeap ∗ R → Q ⟨s, a⟩)
    (hmem : t.dmem ⊨ (runC V needIdx).pre x t.noMem ∗ R)
    (hargs : (runC V needIdx).args x t.noMem) (hacc : (runC V needIdx).acc x t.noMem)
    (hD : t.regs.rbx.toBitVec + BitVec.ofNat 64 0 = x.a)
    (hbp : t.regs.rbp.toBitVec = BitVec.ofNat 64 x.hs.length) (h12 : t.regs.r12.toBitVec = 0#64)
    (hdf : t.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 0) :
    Runs (Kraken.Labels.label! "cap_promote_fire__pin") t Q := by
  obtain ⟨hok0, hvok0, hwf0, -, hlr0, hscr0', hsrc0', -⟩ := id hargs
  have hpz0 : ConLecheX86.Model.Store.PadsOK2 x.st x.img.us := hargs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, hva0, -⟩ := id hacc
  refine (icuts V "cap_promote_fire__pin" 0 x R t).runs_label
    (fun | .loop st img vi done => r_pin hk V hkid x R t Q hout hend st img vi done)
    (.loop x.st x.img x.vi []) rfl ?_ ?_
  · show IPre V x t x.st x.img x.vi [] t ∧ t.regs.rbx.toBitVec + BitVec.ofNat 64 0 = x.a
    refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, h12, Nat.zero_le _, ?_, hok0, hvok0,
      hva0, Grow2.refl _, hwf0, hlr0, Inv2.init hscr0' hsrc0' hpz0, hargs, hacc, hal, hbp⟩, hD⟩
    simp only [List.length_nil, List.take_zero, List.map_nil]; exact .nil
  · show t.dmem ⊨ IMem V x R x.img x.vi [] t
    have e0 : x.a + BitVec.ofNat 64 (4 * 0) = x.a := by simp
    simp only [IMem, List.length_nil, e0, List.drop_zero, ConLecheX86.Prove.Store.pointsToWords32_nil,
      SepProp.emp_sepConj]
    rw [← sepConj_assoc]
    exact hmem

end ConLecheX86.F2.Prove.Cap16.Run
