import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.M1.LinkIntern
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Rapp.PhCsM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp

open ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp
open ConLecheX86.F2.Prove.F11.RappsCode (code)
open ConLecheX86.Prove.F9 (words32RO_splitB)

variable [XHost]

/-! ## `ib_canon_sub` -/

theorem findIdx_vs_none {vs : List (BitVec 32)} {c : Nat}
    (h : ∀ j, j < vs.length → (vs.getD j 0#32).toNat ≠ c) : (vs.map BitVec.toNat).findIdx? (· == c) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hj' : j < vs.length := by simpa using hj
  have := h j hj'
  simp only [List.getElem_map, beq_iff_eq, decide_eq_true_eq] at *
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at this
  simpa using this

theorem findIdx_vs_some {vs : List (BitVec 32)} {c m : Nat} (hm : m < vs.length)
    (heq : (vs.getD m 0#32).toNat = c) (hne : ∀ j, j < m → (vs.getD j 0#32).toNat ≠ c) :
    (vs.map BitVec.toNat).findIdx? (· == c) = some m := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simpa using hm, ?_, fun j hj => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some] at heq
    simpa using heq
  · have h1 := hne j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
    simpa using h1

omit [XHost] in
theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c :=
  ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top,
    ⟨h2.tabs.1.trans h1.tabs.1, h2.tabs.2.1.trans h1.tabs.2.1, h2.tabs.2.2.1.trans h1.tabs.2.2.1,
      h2.tabs.2.2.2.1.trans h1.tabs.2.2.2.1, h2.tabs.2.2.2.2.1.trans h1.tabs.2.2.2.2.1,
      h2.tabs.2.2.2.2.2.trans h1.tabs.2.2.2.2.2⟩⟩

theorem lt32_of_decodeL {st : Store} (hwf : st.WF) {h : Nat} {l : ConLeche.Level} (hd : st.decodeL h = some l) :
    h < 2 ^ 32 := by
  rw [Store.decodeL.eq_def] at hd
  cases hv : st.viewL? h with
  | none => rw [hv] at hd; simp at hd
  | some w => exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hv)).2

theorem lt32_of_decodeE {st : Store} (hwf : st.WF) {h : Nat} {e : ConLeche.Expr} (hd : st.decodeE h = some e) :
    h < 2 ^ 32 := by
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.Walk.view_of_isSome (st := st) (x := h) (by rw [hd]; rfl)
  exact (handle_bounds hwf (node_of_viewE hw)).2

theorem zext32_toNat {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega

omit [XHost] in
/-- The reservation of `ib_canon_sub` as its frame uses it: the pushed word, the callee's return cell, the
callee's reservation. -/
theorem grant3 (r : BitVec 64) (dm : Nat) (hd : dm + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dm + 16)) (dm + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dm) dm) := by
  rw [region_top_split (n := 8) (by omega) hd, show dm + 16 - 8 = dm + 8 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega), show dm + 8 - 8 = dm by omega]
  have e1 : r - BitVec.ofNat 64 8 = r - 8#64 := rfl
  have e2 : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  rw [e1, e2]

theorem stk_call {r : BitVec 64} {dm : Nat} (hdm : dm < 2 ^ 32) (h : StackAt (dm + 16) r) :
    StackAt dm (r - 16#64) := by
  have e : (r - 16#64 - BitVec.ofNat 64 dm - (r - BitVec.ofNat 64 (dm + 16))).toNat = 0 := by
    have : r - 16#64 - BitVec.ofNat 64 dm = r - BitVec.ofNat 64 (dm + 16) := by
      rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dm = D; bv_omega
    rw [this, BitVec.sub_self]; rfl
  exact ⟨h.1.within (by rw [e]; omega), h.2.within (by rw [e]; omega)⟩

omit [XHost] in
theorem kept_tr {t c s : MachineData} (h1 : Kept t c) (h2 : Kept c s) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-- What holds of the entry `t` of a call of `ib_canon_sub` (fixed for the whole call). -/
structure CsFix (V : Tables2) (dm : Nat) (x : CsA V) (vs : List (BitVec 32)) (t : MachineData) : Prop where
  ok : StoreImgOK2 x.st x.img
  vok : V.ok x.st x.img x.vi
  rdi : t.regs.rdi.toBitVec.toNat = x.c + x.v * 2 ^ 32
  c32 : @LT.lt Nat instLTNat x.c (2 ^ 32)
  v32 : @LT.lt Nat instLTNat x.v (2 ^ 32)
  rbp : t.regs.rbp.toBitVec.toNat = x.names.length
  r12 : t.regs.r12.toBitVec.toNat < 2 ^ 32
  bnd : t.regs.r13.toBitVec.toNat + x.names.length ≤ 2 ^ 64
  hvs : vs.map BitVec.toNat = x.names
  rdvs : RdOK t.regs.rbx.toBitVec (4 * vs.length)
  sa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  va : V.acc t.regs.r14.toBitVec x.vi
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  stk : StackAt (dm + 16) t.regs.rsp.toBitVec
  dm32 : dm < 2 ^ 32

inductive CCut | entry | find | hit

/-- The memory of every cut of `ib_canon_sub`: the return cell, the reservation, the store, the other tables, the
names (opened from `HsRO`), the caller's frame. -/
abbrev CsMem {V : Tables2} (dm : Nat) (x : CsA V) (vs : List (BitVec 32)) (R : SepProp) (ra : Int64)
    (t s : MachineData) : DataMem → Prop :=
  SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dm + 16)) (dm + 16) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
      (t.regs.rbx.toBitVec ↦₃₂ᵣ* vs)) ∗ R))

def ccuts (V : Tables2) (dm : Nat) (x : CsA V) (vs : List (BitVec 32)) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts CCut where
  lab | .entry => "ib_canon_sub" | .find => "ib_canon_sub__find" | .hit => "ib_canon_sub__hit"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ CsFix V dm x vs t
    | .find => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ CsFix V dm x vs t ∧ x.v = t.regs.r12.toBitVec.toNat ∧
        s.regs.rax.toBitVec.toNat ≤ x.names.length ∧
        ∀ j, j < s.regs.rax.toBitVec.toNat → (vs.getD j 0#32).toNat ≠ x.c
    | .hit => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ CsFix V dm x vs t ∧ x.v = t.regs.r12.toBitVec.toNat ∧
        s.regs.rax.toBitVec.toNat < x.names.length ∧ (vs.getD s.regs.rax.toBitVec.toNat 0#32).toNat = x.c ∧
        ∀ j, j < s.regs.rax.toBitVec.toNat → (vs.getD j 0#32).toNat ≠ x.c
  mem
    | .entry => fun s => CsMem dm x vs R ra t s
    | .find => fun s => CsMem dm x vs R ra t s
    | .hit => fun s => CsMem dm x vs R ra t s
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .find => fun s => x.names.length + 1 - s.regs.rax.toBitVec.toNat
    | .hit => fun _ => 0

/-- The names, re-closed into `HsRO`. -/
theorem close_hs {L : BitVec 64} {vs : List (BitVec 32)} {hs : List Handle}
    (h : vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) : (L ↦₃₂ᵣ* vs) ⊢ HsRO L hs :=
  fun hh hp => ⟨vs, SepProp.pure_intro h hh hp⟩

/-- A return of `ib_canon_sub`: what the contract's outcome asks. -/
theorem cs_ret {V : Tables2} {d : Nat} (hd : d ≤ 2 ^ 64) {x : CsA V} {vs : List (BitVec 32)} {R : SepProp}
    {ra : Int64} {t st : MachineData} (o : Option Handle) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ConLecheX86.F2.Prove.F11.Replace.canonSubS x.names t.regs.r12.toBitVec.toNat t.regs.r13.toBitVec.toNat x.c x.v x.st = some (o, st') ∧
      st.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F11.Rfv.optH o ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img')
    (hvs : vs.map BitVec.toNat = x.names ∧ RdOK t.regs.rbx.toBitVec (4 * vs.length))
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        (t.regs.rbx.toBitVec ↦₃₂ᵣ* vs)) ∗ R)) :
    (csC V).Outcome d x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hd
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right o (Entails.sepExists_right st' (Entails.sepExists_right img'
    (Entails.sepExists_right vi' (Entails.pure_right hres
      (sepConj_mono_right (sepConj_mono_right (close_hs hvs)))))))

set_option maxHeartbeats 4000000 in
theorem cs_r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm : Nat) (x : CsA V)
    (vs : List (BitVec 32)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ccuts V dm x vs R ra t).Region ((csC V).Outcome (dm + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hfix⟩ := hpre
  have hdm := hfix.dm32
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret (t := t) hfix.stk (by omega)
  have hv : (BitVec.setWidth 32 (s.regs.rdi.toBitVec >>> 32)).toNat = x.v := by
    rw [hdi, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hfix.rdi, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hfix.c32, Nat.zero_add,
      Nat.mod_eq_of_lt hfix.v32]
  have hus : (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat = t.regs.r12.toBitVec.toNat := by
    rw [BitVec.toNat_setWidth, hsaved.2.2.1]; have := hfix.r12; omega
  have hlen := hfix.rbp
  have hlt := t.regs.rbp.toBitVec.isLt
  xrun hk
  ·
    have hc : BitVec.setWidth 32 (s.regs.rdi.toBitVec >>> 32) = BitVec.setWidth 32 s.regs.r12.toBitVec := by
      assumption
    have hvu : x.v = t.regs.r12.toBitVec.toNat := by rw [← hv, ← hus, hc]
    xcut .find
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hfix, hvu, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · exact hm
    · omega
  ·
    have hc : (BitVec.setWidth 32 (s.regs.rdi.toBitVec >>> 32) == BitVec.setWidth 32 s.regs.r12.toBitVec) = false := by
      assumption
    have hvu : ¬ x.v = t.regs.r12.toBitVec.toNat := by
      intro he
      have : BitVec.setWidth 32 (s.regs.rdi.toBitVec >>> 32) = BitVec.setWidth 32 s.regs.r12.toBitVec :=
        BitVec.eq_of_toNat_eq (by rw [hv, hus, he])
      rw [this, beq_self_eq_true] at hc
      cases hc
    xend
    refine cs_ret (by omega) none x.st x.img x.vi (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
      hkept ⟨?_, rfl, hfix.ok, hfix.vok, hfix.va, Grow2.refl _⟩ ⟨hfix.hvs, hfix.rdvs⟩ ?_
    · rw [ConLecheX86.F2.Prove.F11.Replace.canonSubS_eq]; simp only [hvu, ↓reduceIte]
    · show m ⊨ _
      simp only [CsMem] at hm
      rw [hsp] at hm
      exact Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm

set_option maxHeartbeats 4000000 in
theorem cs_r_find {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm : Nat) (x : CsA V)
    (vs : List (BitVec 32)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ccuts V dm x vs R ra t).Region ((csC V).Outcome (dm + 16) x R ra t) .find := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hfix, hvu, hle, hnot⟩ := hpre
  have hdm := hfix.dm32
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret (t := t) hfix.stk (by omega)
  have hbx := hsaved.1
  have hbp := hsaved.2.1
  have hlen := hfix.rbp
  have hvl : vs.length = x.names.length := by rw [← hfix.hvs, List.length_map]
  have hrd : RdOK s.regs.rbx.toBitVec (4 * vs.length) := by rw [hbx]; exact hfix.rdvs
  simp only [CsMem]
  rw [← hbx]
  xrun hk
  ·
    have hc : s.regs.rax.toBitVec.ult s.regs.rbp.toBitVec = true := by assumption
    have hlt : s.regs.rax.toBitVec.toNat < vs.length := by
      rw [hvl, ← hlen, ← hbp]; simpa [BitVec.ult] using hc
    rw [words32RO_splitB _ s.regs.rax.toBitVec vs hlt]
    xrun hk
    ·
      have heq : BitVec.setWidth 32 s.regs.rdi.toBitVec = vs.getD s.regs.rax.toBitVec.toNat 0#32 := by assumption
      have hceq : (vs.getD s.regs.rax.toBitVec.toNat 0#32).toNat = x.c := by
        rw [← heq, BitVec.toNat_setWidth, hdi, hfix.rdi]; have := hfix.c32; omega
      xcut .hit
      · exact ⟨hsp, hsaved, hdf, hkept, hdi, hfix, hvu, by omega, hceq, hnot⟩
      · rw [← words32RO_splitB _ s.regs.rax.toBitVec vs hlt] at hm
        simp only [CsMem]
        rw [← hbx]
        exact hm
      · omega
    ·
      have hne : (BitVec.setWidth 32 s.regs.rdi.toBitVec == vs.getD s.regs.rax.toBitVec.toNat 0#32) = false := by
        assumption
      have hne' : (vs.getD s.regs.rax.toBitVec.toNat 0#32).toNat ≠ x.c := by
        intro h
        have : BitVec.setWidth 32 s.regs.rdi.toBitVec = vs.getD s.regs.rax.toBitVec.toNat 0#32 := by
          apply BitVec.eq_of_toNat_eq
          rw [h, BitVec.toNat_setWidth, hdi, hfix.rdi]; have := hfix.c32; omega
        rw [this, beq_self_eq_true] at hne
        cases hne
      have hlt2 := t.regs.rbp.toBitVec.isLt
      have hi1 : (s.regs.rax.toBitVec + 1#64).toNat = s.regs.rax.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      xcut .find
      · refine ⟨hsp, hsaved, hdf, hkept, hdi, hfix, hvu, ?_, ?_⟩
        · show (s.regs.rax.toBitVec + 1#64).toNat ≤ _
          rw [hi1]; omega
        · show ∀ j, j < (s.regs.rax.toBitVec + 1#64).toNat → _
          rw [hi1]
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
          · exact hnot j h
          · subst h; exact hne'
      · rw [← words32RO_splitB _ s.regs.rax.toBitVec vs hlt] at hm
        simp only [CsMem]
        rw [← hbx]
        exact hm
      · show x.names.length + 1 - (s.regs.rax.toBitVec + 1#64).toNat < _
        rw [hi1]; omega
  ·
    have hc : s.regs.rax.toBitVec.ult s.regs.rbp.toBitVec = false := by assumption
    have hge : x.names.length ≤ s.regs.rax.toBitVec.toNat := by
      rw [← hlen, ← hbp]; simpa [BitVec.ult] using hc
    xend
    refine cs_ret (by omega) none x.st x.img x.vi (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
      hkept ⟨?_, rfl, hfix.ok, hfix.vok, hfix.va, Grow2.refl _⟩ ⟨hfix.hvs, hfix.rdvs⟩ ?_
    · rw [ConLecheX86.F2.Prove.F11.Replace.canonSubS_eq, if_pos hvu, ← hfix.hvs,
        findIdx_vs_none (fun j hj => hnot j (by omega))]
    · show m ⊨ _
      rw [hsp, hbx] at hm
      exact Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm

set_option maxHeartbeats 8000000 in
theorem cs_r_hit {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm : Nat) (hc : RappCallees V dm) (x : CsA V)
    (vs : List (BitVec 32)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ccuts V dm x vs R ra t).Region ((csC V).Outcome (dm + 16) x R ra t) .hit := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hfix, hvu, hlt, hceq, hnot⟩ := hpre
  have hdm := hfix.dm32
  have h13 := hsaved.2.2.2.1
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hfix.al
  have hstk : StackAt dm (s.regs.rsp.toBitVec - 16#64) := by rw [hsp]; exact stk_call hdm hfix.stk
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret (t := t) hfix.stk (by omega)
  have hwP : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp]; exact StackOK.wr (t := t) hfix.stk (by omega) (j := 8) (by omega) (by omega)
  simp only [CsMem]
  rw [grant3 _ _ (by omega), ← h14, ← h15]
  xrun hk
  have e16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
  xcallHe hc.lzero with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [e16]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨hfix.ok, hfix.vok, trivial⟩
  case hacc =>
    simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]; exact ⟨hfix.sa, hfix.va, trivial⟩
  case hstk =>
    show StackAt dm (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [e16]; exact hstk
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14, hends.2.2.2.1.trans h15,
      hends.2.2.2.2.1, kept_tr hkept hends.2.2.2.2.2⟩, any_absorb (any_absorb (any_absorb hm'))⟩))
  case hret =>
    intro s1 _
    refine wpS_open3 (fun st1 img1 vi1 hφ1 => ?_)
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hφ1
    obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, -⟩ := hφ1
    obtain ⟨hwf1, -, hdz⟩ := ConLecheX86.Link.mkLZero2_spec hfix.ok.wf hmk1
    have hz32 := lt32_of_decodeL hok1.wf hdz
    xrun hk
    xcallHe hc.sort with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkSortVC, mkVC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e16]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
    case hdf => rfl
    case hargs =>
      refine ⟨hok1, hvok1, ?_⟩
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [zext32_toNat hz32, hdz]; rfl
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkSortVC, mkVC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨?_, hva1, trivial⟩
      rw [h14, h15]; exact StoreAcc2.of_grow hfix.sa hgr1
    case hstk =>
      show StackAt dm (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [e16]; exact hstk
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14, hends.2.2.2.1.trans h15,
        hends.2.2.2.2.1, kept_tr hkept hends.2.2.2.2.2⟩, any_absorb (any_absorb (any_absorb hm'))⟩))
    case hret =>
      intro s2 _
      refine wpS_open3 (fun st2 img2 vi2 hφ2 => ?_)
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hφ2
      obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, -⟩ := hφ2
      rw [zext32_toNat hz32] at hmk2
      obtain ⟨hwf2, -, hds⟩ := ConLecheX86.Link.mkSort2_spec hwf1 hdz hmk2
      have hs32 := lt32_of_decodeE hok2.wf hds
      xrun hk
      xcallHe hc.fvar with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkFVarVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [e16]
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
      case hdf => rfl
      case hargs =>
        refine ⟨hok2, hvok2, ?_⟩
        simp only [callEntry, Reg64s.get64, Reg64s.set64]
        rw [zext32_toNat hs32, hds]; rfl
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkFVarVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨?_, hva2, trivial⟩
        rw [h14, h15]; exact StoreAcc2.of_grow hfix.sa (grow_trans hgr1 hgr2)
      case hstk =>
        show StackAt dm (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [e16]; exact hstk
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14,
          hends.2.2.2.1.trans h15, hends.2.2.2.2.1, kept_tr hkept hends.2.2.2.2.2⟩,
          any_absorb (any_absorb (any_absorb hm'))⟩))
      case hret =>
        intro s3 _
        refine wpS_open3 (fun st3 img3 vi3 hφ3 => ?_)
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ3
        obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, -⟩ := hφ3
        rw [zext32_toNat hs32] at hmk3
        xrun hk
        xend
        have hvl : vs.length = x.names.length := by rw [← hfix.hvs, List.length_map]
        have hw : (s.regs.r13.toBitVec + s.regs.rax.toBitVec).toNat =
            t.regs.r13.toBitVec.toNat + s.regs.rax.toBitVec.toNat := by
          rw [BitVec.toNat_add, h13, Nat.mod_eq_of_lt]; have := hfix.bnd; omega
        rw [hw] at hmk3
        refine cs_ret (by omega) (some s3.regs.rax.toBitVec.toNat) st3 img3 vi3
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
          ⟨?_, rfl, hok3, hvok3, by rw [← h14]; exact hva3, grow_trans (grow_trans hgr1 hgr2) hgr3⟩
          ⟨hfix.hvs, hfix.rdvs⟩ ?_
        · rw [ConLecheX86.F2.Prove.F11.Replace.canonSubS_eq, if_pos hvu, ← hfix.hvs, findIdx_vs_some (by omega) hceq hnot]
          simp only [hmk1, hmk2, hmk3]
        · show m ⊨ _
          rw [← hsp, ← h14, ← h15, grant3 _ _ (by omega)]
          refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec)
            (sepConj_mono_left (sepConj_mono_left
              (pointsTo64_memRegion _ (s.regs.r13.toBitVec + s.regs.rax.toBitVec))))) ?_
          xsep hm

/-- The names' cells opened from `HsRO` at the entry. -/
theorem sat_open_hs {A B C D R : SepProp} {L : BitVec 64} {hs : List Handle} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((C ∗ D ∗ HsRO L hs) ∗ R)) :
    ∃ vs : List (BitVec 32), (vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) ∧
      m ⊨ A ∗ B ∗ ((C ∗ D ∗ (L ↦₃₂ᵣ* vs)) ∗ R) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [HsRO, sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨vs, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_pure_left_comm D, sepConj_pure_left_comm C, sepConj_assoc (⌜_⌝), sepConj_pure_left_comm B,
    sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨vs, hh.1, h, hh.2, hk⟩

/-- **`ib_canon_sub` meets its contract** on every host that holds the code of `ib_replace_apps`, at every
placement `k`, for every view `V` of the store's other tables, when the makers it calls meet theirs
(`RappCallees V dm`, reservation `dm`). -/
theorem canon_sub_meets_code {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm : Nat)
    (hc : RappCallees V dm) :
    (csC V).Meets (dm + 16) (Kraken.Labels.label! "ib_canon_sub") := by
  intro x R ra t hcall hargs hacc hstk
  have hdm := hc.dm_lt
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hrdi, hc32, hv32, hrbp, hr12, hbnd⟩ := hargs
  simp only [csC] at hmem
  obtain ⟨vs, hvs, hmem'⟩ := sat_open_hs hmem
  have hfix : CsFix V dm x vs t := ⟨hok, hvok, hrdi, hc32, hv32, hrbp, hr12, hbnd, hvs.1, hvs.2, hacc.1, hacc.2,
    hal, hstk, hdm⟩
  exact (ccuts V dm x vs R ra t).runs_label
    (fun | .entry => cs_r_entry hk V dm x vs R ra t | .find => cs_r_find hk V dm x vs R ra t
         | .hit => cs_r_hit hk V dm hc x vs R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hfix⟩ hmem'

end ConLecheX86.F2.Prove.F11.Rapp.PhCsM
