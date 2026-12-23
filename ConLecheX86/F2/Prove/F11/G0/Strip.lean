import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.F2.Prove.F11.WalkArena
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11.G0.StripModel

namespace ConLecheX86.F2.Prove.F11.G0.Strip
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open StripCode (code)

variable [XHost]

/-! ## Facts about the bits the loop reads -/

omit [XHost] in
/-- The tag compare (`movzbl (%r15,%rsi,4), %eax; cmpl %edx, %eax`) in the normaliser's form, when it differs. -/
theorem tag_ne {w : BitVec 32} {d : BitVec 64} {tg : Nat} (hd : d = BitVec.ofNat 64 tg) (htg : tg < 256)
    (hc : (BitVec.setWidth 32 (BitVec.setWidth 8 w) == BitVec.setWidth 32 d) = false) : w.toNat % 256 ≠ tg := by
  intro he
  have : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.setWidth 32 d := by
    apply BitVec.eq_of_toNat_eq
    rw [hd]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp [this] at hc

omit [XHost] in
/-- The tag compare, when equal. -/
theorem tag_eq {w : BitVec 32} {d : BitVec 64} {tg : Nat} (hd : d = BitVec.ofNat 64 tg) (htg : tg < 256)
    (hc : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.setWidth 32 d) : w.toNat % 256 = tg := by
  have := congrArg BitVec.toNat hc
  rw [hd] at this
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
/-- The body unit `h + 2` (`movl 8(%r15,%rsi,4), %esi`). -/
theorem hi_half {us : List (BitVec 32)} {h b : Nat} (hf : us.getD (h + 2) 0 = BitVec.ofNat 32 b)
    (hb : b < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (h + 2) 0#32)).toNat = b := by
  rw [show (0#32 : BitVec 32) = 0 from rfl, hf]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem nat_le3 {a b : Nat} (h : a + 3 ≤ b) : a + 3 ≤ b := h

omit [XHost] in
theorem low32_toNat {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; omega

omit [XHost] in
theorem bodyOr0_of_map {r : Option (List Handle × Handle)} {b : Handle} (h : r.map (·.2) = some b) :
    bodyOr0 r = b := by
  cases r with
  | none => cases h
  | some p => simp only [Option.map_some, Option.some.injEq] at h; exact h

omit [XHost] in
theorem bodyOr0_of_map_none {r : Option (List Handle × Handle)} (h : r.map (·.2) = none) : bodyOr0 r = 0 := by
  cases r with
  | none => rfl
  | some p => cases h

omit [XHost] in
/-- One binder of tag `tg` at `cur` (tag byte `tg`): the domain and the body, units `cur + 1`, `cur + 2`, both nodes
below `cur`. -/
theorem binder_at {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {tg : Nat}
    (htg : tg = 6 ∨ tg = 7) {cur : Handle} {v : NodeE} (hv : st.viewE? cur = some v)
    (ht : ConLecheX86.Prove.Store.tagOf (.e v) = tg) :
    ∃ ty b, bindT tg v = some (ty, b) ∧ us.getD (cur + 1) 0 = BitVec.ofNat 32 ty ∧
      us.getD (cur + 2) 0 = BitVec.ofNat 32 b ∧ (st.viewE? b).isSome ∧
      ty + 3 ≤ cur ∧ b + 3 ≤ cur := by
  obtain ⟨ty, b, hb⟩ := bindT_of_tag htg ht
  have hf := F2.Prove.F11.viewE_fields har hv
  rcases bindT_some hb with rfl | rfl
  · obtain ⟨-, hbv, h1, h2⟩ := ConLecheX86.Prove.F11.echild2 hwf.toWF hv (Or.inr (Or.inl rfl))
    exact ⟨ty, b, hb, hf.1, hf.2, hbv, h1, h2⟩
  · obtain ⟨-, hbv, h1, h2⟩ := ConLecheX86.Prove.F11.echild2 hwf.toWF hv (Or.inr (Or.inr rfl))
    exact ⟨ty, b, hb, hf.1, hf.2, hbv, h1, h2⟩

omit [XHost] in
/-- An expression node takes 3 units or more. -/
theorem units_e_ge (v : NodeE) : 3 ≤ (Node.e v).units :=
  Nat.le_trans (ConLecheX86.Prove.F11.words_e_ge v) (Node.words_le_units _)

/-! ## keep = 0: `ib_strip_pis_body`, `ib_strip_lams_body` -/

inductive Cut0 | pisB | lamsB | loop

/-- At the loop head (keep = 0): the registers of the entry kept, `edx` the tag, `ecx` 0, `rdi` the count left,
`rsi` the current node, and the body of the whole strip is the body of the strip left. -/
def Loop0 (σ : Type) [IndCtx σ] (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (tg : Nat)
    (x : BArgs σ) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdx.toBitVec = BitVec.ofNat 64 tg ∧ s.regs.rcx.toBitVec = 0#64 ∧ (tg = 6 ∨ tg = 7) ∧
  ArenaR (IndCtx.store x.s) x.img ∧ ArenaAcc t.regs.r15.toBitVec x.img ∧
  RdOK (t.regs.r14.toBitVec + 944#64) 8 ∧ RdOK s.regs.rsp.toBitVec 8 ∧
  ((IndCtx.store x.s).viewE? s.regs.rsi.toBitVec.toNat).isSome ∧
  strip t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.s =
    .ok (stripP (IndCtx.store x.s) tg t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat, x.s) ∧
  (stripP (IndCtx.store x.s) tg t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat).map (·.2) =
    (stripP (IndCtx.store x.s) tg s.regs.rdi.toBitVec.toNat s.regs.rsi.toBitVec.toNat).map (·.2)

/-- At an entry (keep = 0): the call's state. -/
def Entry0 (σ : Type) [IndCtx σ] (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (x : BArgs σ)
    (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
  (stripBodyC σ strip).args x s ∧ (stripBodyC σ strip).acc x s ∧ RdOK s.regs.rsp.toBitVec 8

def cuts0 (σ : Type) [IndCtx σ] (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (tg : Nat)
    (x : BArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut0 where
  lab | .pisB => "ib_strip_pis_body" | .lamsB => "ib_strip_lams_body" | .loop => "ib_strip_go__loop"
  pre
    | .pisB => fun s => tg = 7 ∧ Entry0 σ strip x t s
    | .lamsB => fun s => tg = 6 ∧ Entry0 σ strip x t s
    | .loop => fun s => Loop0 σ strip tg x t s
  mem
    | .pisB => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (BCells x t.noMem ∗ R))
    | .lamsB => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (BCells x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (BCells x t.noMem ∗ R))
  meas
    | .pisB => fun _ => 2 ^ 64
    | .lamsB => fun _ => 2 ^ 64
    | .loop => fun s => s.regs.rdi.toBitVec.toNat

/-- A return of a body strip. -/
theorem ret0 {σ : Type} [IndCtx σ] {strip : Nat → Handle → AM σ (Option (List Handle × Handle))} {x : BArgs σ}
    {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ∃ r, strip t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.s = .ok (r, x.s) ∧
      st.regs.rax.toBitVec.toNat = bodyOr0 r)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((Arena t.regs.r15.toBitVec x.img ∗ ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top)) ∗ R)) :
    (stripBodyC σ strip).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [stripBodyC, BCells, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem r0_entry (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (tg : Nat)
    (hS : ∀ s : σ, (IndCtx.store s).WF → ∀ n h, ((IndCtx.store s).viewE? h).isSome →
      strip n h s = .ok (stripP (IndCtx.store s) tg n h, s))
    (x : BArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) (i : Cut0) (hi : i = .pisB ∨ i = .lamsB) :
    (cuts0 σ strip tg x R ra t).Region ((stripBodyC σ strip).Outcome 0 x R ra t) i := by
  rcases hi with rfl | rfl
  all_goals
    xenter hk
    obtain ⟨htg, hsp, hsaved, hdf, hkept, hdi, hsi, ⟨⟨hwf, har⟩, hv⟩, ⟨hrA, hrT⟩, hrS⟩ := hpre
    simp only [BCells] at hmem ⊢
    rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
    xrun hk
    xcut .loop
    · refine ⟨hsp, hsaved, hdf, hkept, by rw [htg], rfl, by omega, ⟨hwf, har⟩, hsaved.2.2.2.2.2 ▸ hrA,
        hsaved.2.2.2.2.1 ▸ hrT, hrS, hv, ?_, ?_⟩
      · rw [← hdi, ← hsi]; exact hS x.s hwf.toWF _ _ hv
      · show _ = Option.map _ (stripP _ _ s.regs.rdi.toBitVec.toNat s.regs.rsi.toBitVec.toNat)
        rw [hdi, hsi]
    · simp only [BCells, MachineData.noMem]
      rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
      xsep hm
    · show s.regs.rdi.toBitVec.toNat < 2 ^ 64
      exact s.regs.rdi.toBitVec.isLt

set_option maxHeartbeats 2000000 in
theorem r0_loop (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (tg : Nat)
    (x : BArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts0 σ strip tg x R ra t).Region ((stripBodyC σ strip).Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdx, hcx, htg, ⟨hwf, har⟩, hrA, hrT, hrS, hv, hstrip, hinv⟩ := hpre
  simp only [BCells] at hmem ⊢
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
  rw [← hsaved.2.2.2.2.2] at hrA
  rw [← hsaved.2.2.2.2.1] at hrT
  obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp hv
  have hcap := hwf.cap_le
  have hlen := har.len
  obtain ⟨h1, hspan⟩ := F2.Prove.F11.viewE_span hwf har hvv
  have htag : (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32).toNat % 256 = Store.tagOf (Node.e v) :=
    F2.Prove.F11.viewE_tag har hvv
  have hw3 := units_e_ge v
  have hj : s.regs.rsi.toBitVec.toNat + 2 < x.img.us.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) hw3) _) hspan
  have hcx32 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 0#32 := by rw [hcx]; rfl
  have hj0 : s.regs.rsi.toBitVec.toNat < x.img.us.length := by omega
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hrA
  have htg256 : tg < 256 := by omega
  xrun hk
  ·
    have h0 : s.regs.rdi.toBitVec = 0#64 := by assumption
    xend
    refine ret0 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨_, hstrip, ?_⟩ ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = _
      rw [low32_toNat (by omega)]
      rw [h0, BitVec.toNat_zero, stripP_zero] at hinv
      exact (bodyOr0_of_map hinv).symm
    · rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]; exact hm
  ·
    have hn0 : (s.regs.rdi.toBitVec == 0#64) = false := by assumption
    have hne := tag_ne hdx htg256 (by assumption)
    rw [htag] at hne
    xend
    refine ret0 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨_, hstrip, ?_⟩ ?_
    · show (0#64 : BitVec 64).toNat = _
      have hr : s.regs.rdi.toBitVec.toNat = (s.regs.rdi.toBitVec.toNat - 1) + 1 := by
        have : s.regs.rdi.toBitVec ≠ 0#64 := by simpa using hn0
        have : s.regs.rdi.toBitVec.toNat ≠ 0 := by
          intro h; apply this; exact BitVec.eq_of_toNat_eq (by simpa using h)
        omega
      rw [hr, stripP_ne hvv (bindT_none htg hne)] at hinv
      exact (bodyOr0_of_map_none hinv).symm
    · rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]; exact hm
  ·
    have hn0 : (s.regs.rdi.toBitVec == 0#64) = false := by assumption
    have heq := tag_eq hdx htg256 (by assumption)
    rw [htag] at heq
    obtain ⟨ty, b, hbt, -, hfl, hbv, hty3, hb3⟩ := binder_at hwf har htg hvv heq
    have hty3' := nat_le3 hty3
    have hb3' := nat_le3 hb3
    have hrdi : s.regs.rdi.toBitVec.toNat ≠ 0 := by
      have : s.regs.rdi.toBitVec ≠ 0#64 := by simpa using hn0
      intro h; apply this; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hb := hi_half hfl (by omega)
    have hd1 : (s.regs.rdi.toBitVec - 1#64).toNat = s.regs.rdi.toBitVec.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    xcut .loop
    · refine ⟨hsp, hsaved, hdf, hkept, hdx, hcx, htg, ⟨hwf, har⟩, hsaved.2.2.2.2.2 ▸ hrA,
        hsaved.2.2.2.2.1 ▸ hrT, hrS, by rw [hb]; exact hbv, hstrip, ?_⟩
      rw [hinv, hb, hd1]
      have hr : s.regs.rdi.toBitVec.toNat = (s.regs.rdi.toBitVec.toNat - 1) + 1 := by omega
      rw [hr, body_bind hvv hbt, Nat.add_sub_cancel]
    · simp only [BCells]
      rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
      xsep hm
    · rw [hd1]; omega

/-- **The keep = 0 loop, for a tag `tg` and its model strip** (`hS`: the strip answers `stripP st tg`): from the
entry `i` (`ib_strip_pis_body` with `tg = 7`, `ib_strip_lams_body` with `tg = 6`), every run reaches the outcome of
`stripBodyC σ strip`. -/
theorem body_meets (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (tg : Nat)
    (hS : ∀ s : σ, (IndCtx.store s).WF → ∀ n h, ((IndCtx.store s).viewE? h).isSome →
      strip n h s = .ok (stripP (IndCtx.store s) tg n h, s))
    (l : String) (hi : tg = 7 ∧ l = "ib_strip_pis_body" ∨ tg = 6 ∧ l = "ib_strip_lams_body") :
    (stripBodyC σ strip).Meets 0 (Kraken.Labels.label! l) := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  have hreg : ∀ j, (cuts0 σ strip tg x R ra t).Region ((stripBodyC σ strip).Outcome 0 x R ra t) j := fun
    | .pisB => r0_entry σ hk strip tg hS x R ra t .pisB (Or.inl rfl)
    | .lamsB => r0_entry σ hk strip tg hS x R ra t .lamsB (Or.inr rfl)
    | .loop => r0_loop σ hk strip tg x R ra t
  have hE : Entry0 σ strip x t t := ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hargs,
    hacc, hstk.ret (by decide)⟩
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (cuts0 σ strip 7 x R ra t).runs_label hreg .pisB rfl ⟨rfl, hE⟩ hmem
  · exact (cuts0 σ strip 6 x R ra t).runs_label hreg .lamsB rfl ⟨rfl, hE⟩ hmem

/-- **`ib_strip_pis_body` meets `stripPisBodyC σ`** (reservation 0): the code the reader reads from the pinned text
`ib_strip_pis.s`, placed anywhere in any host program, for every model state `σ`, every
input, every caller's frame and return address. -/
theorem ib_strip_pis_body_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") :=
  body_meets σ (ConLecheX86.F2.Prove.F11.G0.StripCode.code_eq_text ▸ hk) stripPis 7 (fun _ hwf n h hh => stripPis_ok hwf n h hh) _
    (Or.inl ⟨rfl, rfl⟩)

/-- **`ib_strip_lams_body` meets `stripLamsBodyC σ`** (reservation 0), as `ib_strip_pis_body_meets`. -/
theorem ib_strip_lams_body_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (stripLamsBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_lams_body") :=
  body_meets σ (ConLecheX86.F2.Prove.F11.G0.StripCode.code_eq_text ▸ hk) stripLams 6 (fun _ hwf n h hh => stripLams_ok hwf n h hh) _
    (Or.inr ⟨rfl, rfl⟩)

/-! ## keep = 1: `ib_strip_pis`, `ib_strip_lams` -/

open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)

/-! ### The W_IB list and room, as the loop leaves them -/

omit [XHost] in
theorem pts32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
theorem words32_memRegion : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; omega)]
    exact SepProp.sepConj_mono (pts32_memRegion a v)
      (words32_memRegion vs (a + 4#64) (by simp only [List.length_cons] at h; omega))

omit [XHost] in
theorem cells32_length (hs : List Handle) : (cells32 hs).length = hs.length := List.length_map _

omit [XHost] in
/-- A W_IB list with one more cell at its end. -/
theorem iblist_snoc (top : BitVec 64) (pre : List Handle) (ty : Handle) :
    ConLecheX86.Prove.F11.IbList top (cells32 (pre ++ [ty])) =
      ConLecheX86.Prove.F11.IbList top (cells32 pre) ∗
        ((top + BitVec.ofNat 64 (4 * pre.length)) ↦₃₂ BitVec.ofNat 32 ty) := by
  have e : cells32 (pre ++ [ty]) = cells32 pre ++ [BitVec.ofNat 32 ty] := by
    simp only [cells32, List.map_append, List.map_cons, List.map_nil]
  rw [e, ConLecheX86.Prove.F11.IbList, X86WP.Heap.WordList.words32_append, cells32_length,
    X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, SepProp.sepConj_emp]

omit [XHost] in
theorem bv_eq_add {a b : BitVec 64} {n : Nat} (h : b.toNat = a.toNat + n) : b = a + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem none_mem {top lim p : BitVec 64} {pre : List Handle} (hp : p.toNat = top.toNat + 4 * pre.length)
    (hle : top.toNat + 4 * pre.length ≤ lim.toNat) :
    ConLecheX86.Prove.F11.IbList top (cells32 pre) ∗ memRegion p (lim.toNat - p.toNat) ⊢
      memRegion top (lim.toNat - top.toNat) := by
  have hl := lim.isLt
  rw [show lim.toNat - top.toNat = 4 * pre.length + (lim.toNat - p.toNat) by omega,
    memRegion_split top _ _ (by omega), ← bv_eq_add hp]
  refine SepProp.sepConj_mono ?_ (SepProp.entails_refl _)
  have := words32_memRegion (cells32 pre) top (by rw [cells32_length]; omega)
  rwa [cells32_length] at this

omit [XHost] in
/-- `p + (p AND 4)` (the text's rounding, as the normaliser writes it): the top after a list of `n` cells. -/
theorem round_top {top lim p : BitVec 64} {n : Nat} (hp : p.toNat = top.toNat + 4 * n)
    (hle : top.toNat + 4 * n ≤ lim.toNat) (ht : top.toNat % 8 = 0) (hl : lim.toNat % 8 = 0) :
    (p &&& 4#64) + p = top + BitVec.ofNat 64 (round8 (4 * n)) ∧
      top.toNat + round8 (4 * n) ≤ lim.toNat := by
  have hL := lim.isLt
  have hand : (p &&& 4#64).toNat = p.toNat / 4 % 2 * 4 := by
    rw [BitVec.toNat_and, show (4#64 : BitVec 64).toNat = (2 ^ 1 - 1) <<< 2 by decide,
      ConLecheX86.Prove.Store.and_mask]
  have hr8 : top.toNat + round8 (4 * n) ≤ lim.toNat := by unfold round8; omega
  refine ⟨?_, hr8⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hand, BitVec.toNat_add, BitVec.toNat_ofNat, hp]
  unfold round8
  omega

omit [XHost] in
/-- At the end (keep = 1): the free room from `p` is the pad up to the rounded top and the room above it. -/
theorem done_mem {top lim p : BitVec 64} {n : Nat} (hp : p.toNat = top.toNat + 4 * n)
    (hr8 : top.toNat + round8 (4 * n) ≤ lim.toNat) (h4 : 4 * n ≤ round8 (4 * n)) :
    memRegion p (lim.toNat - p.toNat) =
      memRegion (top + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ∗
        memRegion (top + BitVec.ofNat 64 (round8 (4 * n)))
          (lim.toNat - (top + BitVec.ofNat 64 (round8 (4 * n))).toNat) := by
  have hL := lim.isLt
  have e1 : (top + BitVec.ofNat 64 (round8 (4 * n))).toNat = top.toNat + round8 (4 * n) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e1, show lim.toNat - p.toNat = (round8 (4 * n) - 4 * n) + (lim.toNat - (top.toNat + round8 (4 * n))) by omega,
    memRegion_split p _ _ (by omega), ← bv_eq_add hp]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem round8_ge (n : Nat) : n ≤ round8 n := by unfold round8; omega

omit [XHost] in
/-- The room test passed (`S_IB_LIMIT - p ≥ 4` in 64 bits): four bytes at `p`. -/
theorem room_ge {lim p : BitVec 64} (hle : p.toNat ≤ lim.toNat) (h : BitVec.ult (lim - p) 4#64 = false) :
    p.toNat + 4 ≤ lim.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  have := lim.isLt
  omega

omit [XHost] in
theorem split4 {a : BitVec 64} {n : Nat} (h4 : 4 ≤ n) (hn : n ≤ 2 ^ 64) :
    memRegion a n = memRegion a 4 ∗ memRegion (a + 4#64) (n - 4) := by
  have := memRegion_split a 4 (n - 4) (by omega)
  rwa [show 4 + (n - 4) = n by omega] at this

omit [XHost] in
theorem map_snoc (o : Option (List Handle × Handle)) (pre : List Handle) (ty : Handle) :
    (o.map (fun p => (ty :: p.1, p.2))).map (fun q => (pre ++ q.1, q.2)) =
      o.map (fun q => ((pre ++ [ty]) ++ q.1, q.2)) := by
  cases o <;> simp

omit [XHost] in
/-- The domain unit `h + 1` (`movl 4(%r15,%rsi,4), %eax`), as `movl %eax, (%r9)` stores it. -/
theorem lo_half {us : List (BitVec 32)} {h a : Nat} (hf : us.getD (h + 1) 0 = BitVec.ofNat 32 a) :
    us.getD (h + 1) 0#32 = BitVec.ofNat 32 a := hf

omit [XHost] in
theorem none_frame {Z A B C D F G H R : SepProp} (h : F ∗ G ⊢ H) :
    Z ∗ ((A ∗ B ∗ C ∗ D ∗ F ∗ G) ∗ R) ⊢ Z ∗ ((A ∗ B ∗ C ∗ D ∗ H) ∗ R) :=
  SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.sepConj_mono
    (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
      (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) h)))) (SepProp.entails_refl _))

omit [XHost] in
theorem end_mem3 {m : DataMem} {A B R : SepProp} (hm : m ⊨ A ∗ B ∗ R) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of a list strip. -/
theorem ret1 {σ : Type} [IndCtx σ] {strip : Nat → Handle → AM σ (Option (List Handle × Handle))} {x : LArgs σ}
    {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (r : Option (List Handle × Handle))
    (hstrip : strip t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.s = .ok (r, x.s))
    (hrax : st.regs.rax.toBitVec.toNat = bodyOr0 r) (hrdx : r.isSome → st.regs.rdx.toBitVec = x.top)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((Arena t.regs.r15.toBitVec x.img ∗ StripOut t.regs.r14.toBitVec x.base x.top x.lim r) ∗ R)) :
    (stripListC σ strip).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨r, hstrip, hrax, hrdx⟩⟩
  apply sysv_ret_mem (by omega)
  simp only [stripListC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono ?_ (SepProp.entails_refl _))) hm
  exact SepProp.entails_trans (SepProp.pure_intro hstrip) (SepProp.sepExists_intro (P := fun r' =>
    ⌜strip t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.s = .ok (r', x.s)⌝ ∗
      (Arena t.regs.r15.toBitVec x.img ∗ StripOut t.regs.r14.toBitVec x.base x.top x.lim r')) r)

inductive Cut1 | pis | lams | loop (pre : List Handle)

def Loop1 (σ : Type) [IndCtx σ] (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (tg : Nat)
    (x : LArgs σ) (t : MachineData) (pre : List Handle) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdx.toBitVec = BitVec.ofNat 64 tg ∧ s.regs.rcx.toBitVec = 1#64 ∧ (tg = 6 ∨ tg = 7) ∧
  s.regs.r8.toBitVec = x.top ∧ s.regs.r9.toBitVec.toNat = x.top.toNat + 4 * pre.length ∧
  x.top.toNat + 4 * pre.length ≤ x.lim.toNat ∧ IbRoomOK x.base x.top x.lim ∧
  ArenaR (IndCtx.store x.s) x.img ∧ ArenaAcc t.regs.r15.toBitVec x.img ∧
  IbRoomAcc t.regs.r14.toBitVec x.top x.lim ∧ RdOK s.regs.rsp.toBitVec 8 ∧
  ((IndCtx.store x.s).viewE? s.regs.rsi.toBitVec.toNat).isSome ∧
  strip t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.s =
    .ok (stripP (IndCtx.store x.s) tg t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat, x.s) ∧
  stripP (IndCtx.store x.s) tg t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat =
    (stripP (IndCtx.store x.s) tg s.regs.rdi.toBitVec.toNat s.regs.rsi.toBitVec.toNat).map
      (fun q => (pre ++ q.1, q.2))

/-- At an entry (keep = 1): the call's state. -/
def Entry1 (σ : Type) [IndCtx σ] (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (x : LArgs σ)
    (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
  (stripListC σ strip).args x s ∧ (stripListC σ strip).acc x s ∧ RdOK s.regs.rsp.toBitVec 8

/-- The memory at the loop head (keep = 1). -/
def LoopMem1 {σ : Type} (x : LArgs σ) (t : MachineData) (pre : List Handle) (p : BitVec 64) : SepProp :=
  Arena t.regs.r15.toBitVec x.img ∗ ((t.regs.r14.toBitVec + 936#64) ↦₆₄ x.base) ∗
    ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗ ((t.regs.r14.toBitVec + 952#64) ↦₆₄ x.lim) ∗
    IbList x.top (cells32 pre) ∗ memRegion p (x.lim.toNat - p.toNat)

def cuts1 (σ : Type) [IndCtx σ] (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (tg : Nat)
    (x : LArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut1 where
  lab | .pis => "ib_strip_pis" | .lams => "ib_strip_lams" | .loop _ => "ib_strip_go__loop"
  pre
    | .pis => fun s => tg = 7 ∧ Entry1 σ strip x t s
    | .lams => fun s => tg = 6 ∧ Entry1 σ strip x t s
    | .loop pre => fun s => Loop1 σ strip tg x t pre s
  mem
    | .pis => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (LCells x t.noMem ∗ R))
    | .lams => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (LCells x t.noMem ∗ R))
    | .loop pre => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (LoopMem1 x t pre s.regs.r9.toBitVec ∗ R))
  meas
    | .pis => fun _ => 2 ^ 64
    | .lams => fun _ => 2 ^ 64
    | .loop _ => fun s => s.regs.rdi.toBitVec.toNat

theorem r1_entry (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (tg : Nat)
    (hS : ∀ s : σ, (IndCtx.store s).WF → ∀ n h, ((IndCtx.store s).viewE? h).isSome →
      strip n h s = .ok (stripP (IndCtx.store s) tg n h, s))
    (x : LArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) (i : Cut1) (hi : i = .pis ∨ i = .lams) :
    (cuts1 σ strip tg x R ra t).Region ((stripListC σ strip).Outcome 0 x R ra t) i := by
  rcases hi with rfl | rfl
  all_goals
    xenter hk
    obtain ⟨htg, hsp, hsaved, hdf, hkept, hdi, hsi, ⟨⟨hwf, har⟩, hv, hok⟩, ⟨hrA, hacc⟩, hrS⟩ := hpre
    obtain ⟨hr936, hw944, hr952, hwroom⟩ := hacc
    simp only [LCells, IbRoom] at hmem ⊢
    rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
    xrun hk
    xcut .loop []
    · have h14 := hsaved.2.2.2.2.1
      refine ⟨hsp, hsaved, hdf, hkept, by rw [htg], rfl, by omega, rfl, by simp, by simpa using hok.le2, hok,
        ⟨hwf, har⟩, hsaved.2.2.2.2.2 ▸ hrA, ⟨h14 ▸ hr936, h14 ▸ hw944, h14 ▸ hr952, hwroom⟩, hrS, hv, ?_, ?_⟩
      · rw [← hdi, ← hsi]; exact hS x.s hwf.toWF _ _ hv
      · show _ = Option.map _ (stripP _ _ s.regs.rdi.toBitVec.toNat s.regs.rsi.toBitVec.toNat)
        rw [hdi, hsi]
        cases stripP (IndCtx.store x.s) tg t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat <;> rfl
    · simp only [LoopMem1, cells32, List.map_nil, X86WP.Heap.pointsToWords32_nil, SepProp.emp_sepConj]
      rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
      xsep hm
    · exact s.regs.rdi.toBitVec.isLt

set_option maxHeartbeats 4000000 in
theorem r1_loop (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (tg : Nat)
    (x : LArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) (pre : List Handle) :
    (cuts1 σ strip tg x R ra t).Region ((stripListC σ strip).Outcome 0 x R ra t) (.loop pre) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdx, hcx, htg, hr8, hr9, hple, hok, ⟨hwf, har⟩, hrA, hacc, hrS, hv, hstrip,
    hinv⟩ := hpre
  have hacc0 := hacc
  obtain ⟨hr936, hw944, hr952, hwroom⟩ := hacc
  simp only [LoopMem1] at hmem ⊢
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
  rw [← hsaved.2.2.2.2.2] at hrA
  rw [← hsaved.2.2.2.2.1] at hr936 hw944 hr952
  obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp hv
  have hcap := hwf.cap_le
  have hlen := har.len
  obtain ⟨h1, hspan⟩ := F2.Prove.F11.viewE_span hwf har hvv
  have htag : (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32).toNat % 256 = Store.tagOf (Node.e v) :=
    F2.Prove.F11.viewE_tag har hvv
  have hw3 := units_e_ge v
  have hj : s.regs.rsi.toBitVec.toNat + 2 < x.img.us.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) hw3) _) hspan
  have hcx32 : BitVec.setWidth 32 s.regs.rcx.toBitVec ≠ 0#32 := by rw [hcx]; decide
  have hj0 : s.regs.rsi.toBitVec.toNat < x.img.us.length := by omega
  have hj1 : s.regs.rsi.toBitVec.toNat + 1 < x.img.us.length := by omega
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hrA
  have htg256 : tg < 256 := by omega
  have hL := x.lim.isLt
  have hp_le : s.regs.r9.toBitVec.toNat ≤ x.lim.toNat := by omega
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩,
      end_mem3 hm⟩
  ·
    have hroom := room_ge hp_le (by assumption)
    have hn0 : (s.regs.rdi.toBitVec == 0#64) = false := by assumption
    have heq := tag_eq hdx htg256 (by assumption)
    rw [htag] at heq
    obtain ⟨ty, b, hbt, hfl1, hfl, hbv, hty3, hb3⟩ := binder_at hwf har htg hvv heq
    have hty3' := nat_le3 hty3
    have hb3' := nat_le3 hb3
    have hrdi : s.regs.rdi.toBitVec.toNat ≠ 0 := by
      have : s.regs.rdi.toBitVec ≠ 0#64 := by simpa using hn0
      intro h; apply this; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hb := hi_half hfl (by omega)
    have hlo := lo_half hfl1
    have hd1 : (s.regs.rdi.toBitVec - 1#64).toNat = s.regs.rdi.toBitVec.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have e4 : (s.regs.r9.toBitVec + 4#64).toNat = s.regs.r9.toBitVec.toNat + 4 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [split4 (a := s.regs.r9.toBitVec) (by omega) (by omega)]
    xrun hk
    xcut (.loop (pre ++ [ty]))
    · refine ⟨hsp, hsaved, hdf, hkept, hdx, hcx, htg, hr8, ?_, ?_, hok, ⟨hwf, har⟩, hsaved.2.2.2.2.2 ▸ hrA,
        hacc0, hrS, by rw [hb]; exact hbv, hstrip, ?_⟩
      · show (s.regs.r9.toBitVec + 4#64).toNat = _
        rw [e4, List.length_append, List.length_singleton]; omega
      · rw [List.length_append, List.length_singleton]; omega
      · rw [hinv, hb, hd1]
        have hr : s.regs.rdi.toBitVec.toNat = (s.regs.rdi.toBitVec.toNat - 1) + 1 := by omega
        rw [hr, stripP_bind hvv hbt, Nat.add_sub_cancel, map_snoc]
    · simp only [LoopMem1]
      rw [iblist_snoc, ← bv_eq_add hr9]
      rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
      rw [hlo] at hm
      rw [e4, Nat.sub_add_eq]
      xsep hm
    · show (s.regs.rdi.toBitVec - 1#64).toNat < _
      rw [hd1]; omega
  ·
    have h0 : s.regs.rdi.toBitVec = 0#64 := by assumption
    xend
    obtain ⟨htop', hle8⟩ := round_top hr9 hple hok.al_top hok.al_lim
    rw [htop', done_mem hr9 hle8 (round8_ge _)] at hm
    have hres : stripP (IndCtx.store x.s) tg t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat =
        some (pre, s.regs.rsi.toBitVec.toNat) := by
      rw [hinv, h0, BitVec.toNat_zero, stripP_zero]; simp
    rw [hres] at hstrip
    refine ret1 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept _ hstrip ?_ (fun _ => hr8) ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = _
      rw [low32_toNat (by omega)]; rfl
    · have htr : (x.top + BitVec.ofNat 64 (round8 (4 * pre.length))).toNat =
          x.top.toNat + round8 (4 * pre.length) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hok0 : IbRoomOK x.base (x.top + BitVec.ofNat 64 (round8 (4 * pre.length))) x.lim := by
        have h1 := hok.le1; have h2 := hok.le2; have h3 := hok.al_top; have h4 := hok.al_lim
        refine ⟨?_, ?_, ?_, h4⟩ <;> rw [htr] <;> unfold round8 at hle8 ⊢ <;> omega
      have hok' : IbRoomGrow x.base x.top (round8 (4 * pre.length)) x.lim :=
        ⟨hok0, by have h := hok0.le2; rw [htr] at h; exact h⟩
      simp only [StripOut, IbOut, X86WP.Heap.pure_sepConj_of_true hok', IbRoom]
      rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
      xsep hm
  ·
    have hn0 : (s.regs.rdi.toBitVec == 0#64) = false := by assumption
    have hne := tag_ne hdx htg256 (by assumption)
    rw [htag] at hne
    xend
    have hres : stripP (IndCtx.store x.s) tg t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = none := by
      have hr : s.regs.rdi.toBitVec.toNat = (s.regs.rdi.toBitVec.toNat - 1) + 1 := by
        have : s.regs.rdi.toBitVec ≠ 0#64 := by simpa using hn0
        have : s.regs.rdi.toBitVec.toNat ≠ 0 := by
          intro h; apply this; exact BitVec.eq_of_toNat_eq (by simpa using h)
        omega
      rw [hinv, hr, stripP_ne hvv (bindT_none htg hne)]; rfl
    rw [hres] at hstrip
    refine ret1 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept _ hstrip
      (by show (0#64 : BitVec 64).toNat = _; rfl) (fun h => by simp at h) ?_
    simp only [StripOut, IbRoom]
    rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
    exact SepProp.Satisfies.mono (none_frame (none_mem hr9 hple)) hm

/-- **The keep = 1 loop, for a tag `tg` and its model strip** (`hS`: the strip answers `stripP st tg`): from the
entry `ib_strip_pis` (`tg = 7`) or `ib_strip_lams` (`tg = 6`), every run reaches the outcome of `stripListC σ strip`. -/
theorem list_meets (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) (tg : Nat)
    (hS : ∀ s : σ, (IndCtx.store s).WF → ∀ n h, ((IndCtx.store s).viewE? h).isSome →
      strip n h s = .ok (stripP (IndCtx.store s) tg n h, s))
    (l : String) (hi : tg = 7 ∧ l = "ib_strip_pis" ∨ tg = 6 ∧ l = "ib_strip_lams") :
    (stripListC σ strip).Meets 0 (Kraken.Labels.label! l) := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  have hreg : ∀ j, (cuts1 σ strip tg x R ra t).Region ((stripListC σ strip).Outcome 0 x R ra t) j := fun
    | .pis => r1_entry σ hk strip tg hS x R ra t .pis (Or.inl rfl)
    | .lams => r1_entry σ hk strip tg hS x R ra t .lams (Or.inr rfl)
    | .loop pre => r1_loop σ hk strip tg x R ra t pre
  have hE : Entry1 σ strip x t t := ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hargs,
    hacc, hstk.ret (by decide)⟩
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (cuts1 σ strip 7 x R ra t).runs_label hreg .pis rfl ⟨rfl, hE⟩ hmem
  · exact (cuts1 σ strip 6 x R ra t).runs_label hreg .lams rfl ⟨rfl, hE⟩ hmem

/-- **`ib_strip_pis` meets `stripPisC σ`** (reservation 0): the code the reader reads from the pinned text
`ib_strip_pis.s`, placed anywhere in any host program, for every model state `σ`, every
input, every caller's frame and return address. -/
theorem ib_strip_pis_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (stripPisC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis") :=
  list_meets σ (ConLecheX86.F2.Prove.F11.G0.StripCode.code_eq_text ▸ hk) stripPis 7 (fun _ hwf n h hh => stripPis_ok hwf n h hh) _
    (Or.inl ⟨rfl, rfl⟩)

/-- **`ib_strip_lams` meets `stripLamsC σ`** (reservation 0), as `ib_strip_pis_meets`. -/
theorem ib_strip_lams_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (stripLamsC σ).Meets 0 (Kraken.Labels.label! "ib_strip_lams") :=
  list_meets σ (ConLecheX86.F2.Prove.F11.G0.StripCode.code_eq_text ▸ hk) stripLams 6 (fun _ hwf n h hh => stripLams_ok hwf n h hh) _
    (Or.inr ⟨rfl, rfl⟩)

end ConLecheX86.F2.Prove.F11.G0.Strip
