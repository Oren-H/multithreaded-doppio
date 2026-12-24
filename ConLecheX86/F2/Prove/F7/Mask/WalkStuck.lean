import ConLecheX86.F2.Prove.F7.Mask.WalkMem
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.MipBase
import ConLecheX86.F2.Prove.F11.StreamClosed

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

/-! ## The model -/

section Model

variable {fe : EnvV} {σ σ' : RState} {h : Handle} {E L : List MV} {p : MF} {w : MW}

theorem other_run : maskOther h E L w σ = .ok (if (anyOpen (E.take (σ.store.lbr h)) || anyOpen L) = true then w.no else .ret true w, σ) := by
  unfold maskOther
  rw [bind_val (run_lbr h)]
  split <;> rfl

theorem stuck_shut (ho : anyOpen L = false) : maskStuckF2 fe h L p w σ = .ok (.ret true w, σ) := by
  unfold maskStuckF2
  rw [if_neg (by simp [ho])]; rfl

theorem stuck_loop (ho : anyOpen L = true) : maskStuckF2 fe h L .loop w σ = .ok (.q L w, σ) := by
  unfold maskStuckF2
  rw [if_pos ho]; rfl

/-- What a turn does by the answer of the head's record at the place `p`. -/
def meetN (p : MF) (L : List MV) (w : MW) : Option Bool → MNext
  | none => w.no
  | some false => .q L w
  | some true => if p = .new then .ret true w else w.no

theorem stuck_meet (ho : anyOpen L = true) (hp : p ≠ .loop) {o : Option Bool} (hk : maskKnownF2 fe h σ = .ok (o, σ')) :
    maskStuckF2 fe h L p w σ = .ok (meetN p L w o, σ') := by
  unfold maskStuckF2
  rw [if_pos ho]
  cases p with
  | loop => exact absurd rfl hp
  | new =>
    show (maskKnownF2 fe h >>= _) σ = _
    rw [bind_val hk]
    rcases o with _ | _ | _ <;> rfl
  | field =>
    show ((maskKnownF2 fe h >>= _) >>= _) σ = _
    rw [bind_assoc', bind_val hk]
    rcases o with _ | _ | _ <;> rfl

end Model

section Equations

variable {V : KView} {x : KArgs V WA} {lv : Nat} {g : St V} {w w' : MW} {X : RM MNext} {σ' : RState} {xi' : KImg V} {φ' : Nat} {b : Bool} {L : List MV}

/-- A turn that ends the walk. -/
theorem StepIs.ends (H : StepIs x lv g w X) (h : X g.σ = .ok (.ret b w', σ')) : EndIs x lv { g with σ := σ', xi := xi', φ := φ' } b w' :=
  H.trans (bind_val h)

/-- A turn that ends in the questions. -/
theorem StepIs.asks (H : StepIs x lv g w X) (h : X g.σ = .ok (.q L w', σ')) :
    RunIs x lv { g with σ := σ', xi := xi', φ := φ' } (maskAsk (maskPlaceF2 x.fe lv) L w') := H.trans (bind_val h)

/-- Where a walk is refused and no kept answer lacks. -/
theorem WalkS.wait_no (H : WalkS x lv g w) : g.ws.getD 3 0#64 ≠ 0#64 ↔ w.wait = true := by
  rw [H.area.wait.1, H.area.wait.2]
  exact ⟨fun h => absurd rfl h, fun h => Bool.noConfusion h⟩

end Equations

/-! ## The words -/

theorem openBit_zero : openBit 0#64 = false := by decide

theorem anyOpen_nil : anyOpen [] = false := rfl

/-- `orl; testl %eax, %eax; jns`: the open bit with one value more. -/
theorem openMsb_or (r w : BitVec 64) : BitVec.msb (BitVec.setWidth 32 r ||| BitVec.setWidth 32 (w >>> 32)) = (openBit r || w.getLsbD 63) := by
  have h := openBit_or r w
  rw [← openBit_msb] at h
  simpa using h

/-- A place whose word is 0 is the loop. -/
theorem placeR_zero {y : BitVec 64} {p : MF} (h : placeR y p) (h0 : y = 0#64) : p = .loop := by
  subst h0
  cases p with
  | loop => rfl
  | new => exact absurd rfl h.1
  | field =>
    have h' : (0#64 : BitVec 64) = 32#64 := h
    exact absurd h' (by decide)

theorem placeR_ne {y : BitVec 64} {p : MF} (h : placeR y p) (h0 : (y == 0#64) = false) : p ≠ .loop := by
  rintro rfl
  rw [show y = 0#64 from h] at h0
  exact Bool.false_ne_true h0.symm

theorem code_ult {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c ≤ 2) :
    (BitVec.setWidth 32 r).ult 1#32 = decide (c < 1) ∧ (1#32).ult (BitVec.setWidth 32 r) = decide (1 < c) := by
  have h : (BitVec.setWidth 32 r).toNat = c := by rw [BitVec.toNat_setWidth, hr]; omega
  constructor <;> (unfold BitVec.ult; rw [h]; rfl)

/-- The proof record that a code says. -/
theorem code_map (o : Option ConLeche.PropWhen) : (pwCode o < 1 ∧ o.map (·.isProp) = none) ∨ (pwCode o = 1 ∧ o.map (·.isProp) = some false) ∨
    (1 < pwCode o ∧ o.map (·.isProp) = some true) := by
  cases o with
  | none => exact .inl ⟨Nat.zero_lt_one, rfl⟩
  | some pw =>
    cases h : pw.isProp
    · exact .inr (.inl ⟨by simp [pwCode, h], by simp [h]⟩)
    · exact .inr (.inr ⟨by simp [pwCode, h], by simp [h]⟩)

/-- The open bits of the arguments from the first one on, one more. -/
theorem anyOpen_args {L : List MV} {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ L.length) :
    anyOpen (L.take (L.length - (j - 1))) = (anyOpen (L.take (L.length - j)) || (L[L.length - j]'(by omega)).isOpen) := by
  rw [show L.length - (j - 1) = L.length - j + 1 by omega]
  exact anyOpen_take_succ (by omega)

section
variable {V : KView} {x : KArgs V WA} {lv : Nat} {g : St V} {w : MW} {L : List MV} {p : MF} {s : MachineData}

/-- **The word of the argument `j` words up from the frame's beginning, less one**: its open bit. -/
theorem ArgS.bit (H : ArgS x lv g w L p s) (hwf : ∀ t, LiveE g.σ.store t → t < 2 ^ 32) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ L.length) :
    (g.ws.getD (frameAt lv + (j - 1)) 0#64).getLsbD 63 = (L[L.length - j]'(by omega)).isOpen := by
  have h := H.args.2 (L.length - j) (by omega)
  rw [show L.length - 1 - (L.length - j) = j - 1 by omega] at h
  have h2 := H.area.nx.2
  have hc : maskEnvCap = 1787 := rfl
  exact h.bit H.area.row.2.2 (by omega) hwf

/-- `orl -4(%r11,%rcx,8), %eax`: the high half of that word. -/
theorem arg_at (A : BitVec 64) {lv j : Nat} {r11 rcx : BitVec 64} (hl : lv ≤ maskLevels) (h11 : r11 = frameP A lv) (hcx : rcx.toNat = j) (h1 : 1 ≤ j) (hj : j ≤ 31) :
    AtW A (r11 + rcx * 8#64 - 4#64) (frameAt lv + (j - 1)) 4 := by
  have hc : maskLevels = 7 := rfl
  refine ⟨?_, by unfold frameAt; omega, by decide⟩
  subst h11
  have hr : rcx = BitVec.ofNat 64 j := BitVec.eq_of_toNat_eq (by rw [hcx, BitVec.toNat_ofNat]; omega)
  subst hr
  unfold frameP
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- `248(%r11)`: the place. -/
theorem place_at (A : BitVec 64) {lv : Nat} {r11 : BitVec 64} (hl : lv ≤ maskLevels) (h11 : r11 = frameP A lv) : AtW A (r11 + 248#64) (frameAt lv + 31) 0 := by
  subst h11
  exact frame_at A (i := 31) hl (by decide)

/-- `32(%rbp)`: the frame's word. -/
theorem word4_at {A r : BitVec 64} (h : r = A) : AtW A (r + 32#64) 4 0 := by
  subst h; exact ⟨rfl, by decide, by decide⟩

end

/-! ## The regions -/

section Regions

variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)

attribute [local xside] rdA rdAhi rdAlo wrA

set_option maxHeartbeats 4000000 in
include hk in
theorem r_other (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.other g w h E L p) := by
  xenter hk
  obtain ⟨hF, hH, hS⟩ := hpre
  have hok := hF.rep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hH.live
  have hsp := viewE_span hok hv
  simp only [Handle] at hsp
  have hU := hF.units
  have hix : s.regs.rbx.toBitVec.toNat < g.xi.img.us.length := by rw [hH.rbx]; omega
  have h4 := word4_at hF.rbp
  have hr4 := h4.rd (n := 8) hF.rd (by decide)
  have hws := hF.len
  have hrng : (BitVec.setWidth 32 (BitVec.setWidth 16 (g.xi.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16))).toNat = g.σ.store.lbr h := by
    rw [hH.rbx]; exact F11.StreamClosed.lbr_load hok hv
  have hl : g.σ.store.lbr h < 65536 := by
    rw [← hrng, BitVec.toNat_setWidth]
    have := (BitVec.setWidth 16 (g.xi.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)).isLt
    omega
  have hdf := hF.df
  have hkept := hF.kept
  simp only [Cut.mem]
  rw [memF_split, ← hF.r15]
  xrun hk
  ·
    rename_i hz
    have h0 : g.σ.store.lbr h = 0 := by rw [← hrng, hz]; rfl
    xcut (.othera g w h E L p)
    · exact ⟨hF.same, hH.regs, hH.frame, by rw [h0, List.take_zero]; exact openBit_zero, hS⟩
    · show m ⊨ MemF _ x R ra t g s.regs.rsp.toBitVec
      rw [memF_split, ← hF.r15]; exact hm
    · show _ * _ + _ < _ * _ + _
      omega
  · rename_i hz
    have h0 : g.σ.store.lbr h ≠ 0 := by
      intro h0
      rw [h0] at hrng
      exact Bool.false_ne_true (hz.symm.trans (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hrng)))
    xcut (.othere g w h E L p 0)
    · refine ⟨hF.same, hH.regs, hH.frame, by omega, ?_, by simp, by rw [List.take_zero]; exact openBit_zero, hS⟩
      show (BitVec.setWidth 64 _).toNat = _
      rw [BitVec.toNat_setWidth, hrng]; omega
    · show m ⊨ MemF _ x R ra t g s.regs.rsp.toBitVec
      rw [memF_split, ← hF.r15]; exact hm
    · show _ * _ + _ < _ * _ + _
      omega

set_option maxHeartbeats 4000000 in
include hk in
theorem r_othere (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) (j : Nat) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.othere g w h E L p j) := by
  xenter hk
  obtain ⟨hF, hH, h11, hj, hcx, hsi, hbit, hS⟩ := hpre
  have hjE : j < E.length := Nat.lt_of_lt_of_le hj hH.lbr
  obtain ⟨top, hr12, htop, h5, h1792, hV⟩ := hH.env.get hjE hH.area.nx.2
  have hat := (env_at hr12 (i := j) (by omega) h1792).2
  have he : s.regs.rsi.toBitVec - 4#64 = s.regs.r12.toBitVec - BitVec.ofNat 64 (8 * j + 4) := by
    rw [hsi]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [← he] at hat
  have hrd := hat.rd (n := 4) hF.rd (by decide)
  have hb := hV.bit hH.area.row.2.2 (by omega) hF.lt32
  have hws := hF.len
  have hcx1 : (s.regs.rcx.toBitVec - 1#64).toNat = g.σ.store.lbr h - (j + 1) := by
    have := s.regs.rcx.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsi1 : s.regs.rsi.toBitVec - 8#64 = s.regs.r12.toBitVec - BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [hsi]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hdf := hF.df
  have hkept := hF.kept
  simp only [Cut.mem, MemF]
  xrun hk
  ·
    rename_i hz
    have hne := F11.StreamClosed.toNat_ne_of_beq (by decide) hz
    xcut (.othere g w h E L p (j + 1))
    · refine ⟨hF.same, hH.regs, h11, by omega, hcx1, hsi1, ?_, hS⟩
      rw [anyOpen_take_succ hjE, ← hbit, ← hb]
      exact openBit_or _ _
    · exact hm
    · show _ * _ + (_ + _) < _ * _ + (_ + _)
      omega
  · rename_i hz
    have h1 : g.σ.store.lbr h = j + 1 := by
      have := congrArg BitVec.toNat hz
      rw [hcx] at this
      have e : (1#64).toNat = 1 := rfl
      omega
    xcut (.othera g w h E L p)
    · refine ⟨hF.same, hH.regs, h11, ?_, hS⟩
      rw [h1, anyOpen_take_succ hjE, ← hbit, ← hb]
      exact openBit_or _ _
    · exact hm
    · show _ * _ + _ < _ * _ + (_ + _)
      omega

set_option maxHeartbeats 4000000 in
include hk in
theorem r_othera (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.othera g w h E L p) := by
  xenter hk
  obtain ⟨hF, hH, h11, hbit, hS⟩ := hpre
  have h31 := hH.args.1
  have h13 := hH.r13
  have hdf := hF.df
  have hkept := hF.kept
  simp only [Cut.mem, MemF]
  xrun hk
  ·
    rename_i hz
    have h0 : L = [] := List.eq_nil_of_length_eq_zero (by rw [← h13, hz]; rfl)
    xcut (.othert g w h E L p)
    · refine ⟨hF.same, hH.regs, ?_, hS⟩
      rw [h0, anyOpen_nil, Bool.or_false]; exact hbit
    · exact hm
    · show _ * _ + _ < _ * _ + _
      omega
  · rename_i hz
    have hne := F11.StreamClosed.toNat_ne_of_beq (by decide) hz
    xcut (.otherl g w h E L p L.length)
    · refine ⟨hF.same, hH.regs, h11, h13, by omega, Nat.le_refl _, ?_, hS⟩
      rw [Nat.sub_self, List.take_zero, anyOpen_nil, Bool.or_false]; exact hbit
    · exact hm
    · show _ * _ + (_ + _) < _ * _ + _
      omega

set_option maxHeartbeats 4000000 in
include hk in
theorem r_otherl (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) (j : Nat) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.otherl g w h E L p j) := by
  xenter hk
  obtain ⟨hF, hH, h11, hcx, h1, hj, hbit, hS⟩ := hpre
  have h31 := hH.args.1
  have hat := arg_at x.a.A hH.area.lv h11 hcx h1 (by omega)
  have hrd := hat.rd (n := 4) hF.rd (by decide)
  have hb := hH.bit hF.lt32 h1 hj
  have hlt : frameAt lv + (j - 1) < g.ws.length := by rw [hF.len]; exact hat.lt
  have hcx1 : (s.regs.rcx.toBitVec - 1#64).toNat = j - 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hdf := hF.df
  have hkept := hF.kept
  simp only [Cut.mem, MemF]
  xrun hk
  ·
    rename_i hz
    have hne := F11.StreamClosed.toNat_ne_of_beq (by decide) hz
    xcut (.otherl g w h E L p (j - 1))
    · refine ⟨hF.same, hH.regs, h11, hcx1, by omega, by omega, ?_, hS⟩
      rw [anyOpen_args h1 hj, ← Bool.or_assoc, ← hbit, ← hb]
      exact openBit_or _ _
    · exact hm
    · show _ * _ + (_ + _) < _ * _ + (_ + _)
      omega
  · rename_i hz
    have hj1 : j = 1 := by rw [← hcx, hz]; rfl
    subst hj1
    have ha := anyOpen_args h1 hj
    rw [Nat.sub_self, Nat.sub_zero, List.take_length] at ha
    xcut (.othert g w h E L p)
    · refine ⟨hF.same, hH.regs, ?_, hS⟩
      rw [ha, ← Bool.or_assoc, ← hbit, ← hb]
      exact openBit_or _ _
    · exact hm
    · show _ * _ + _ < _ * _ + (_ + _)
      omega

set_option maxHeartbeats 4000000 in
include hk in
theorem r_othert (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.othert g w h E L p) := by
  xenter hk
  obtain ⟨hF, hH, hbit, hS⟩ := hpre
  have hdf := hF.df
  have hkept := hF.kept
  have hr := other_run (σ := g.σ) (h := h) (E := E) (L := L) (w := w)
  simp only [Cut.mem, MemF]
  xrun hk
  ·
    rename_i hz
    rw [openBit_msb, hbit] at hz
    rw [hz] at hr
    xcut (.yes g w)
    · exact ⟨hF.same, hH.toWalkS, hS.ends hr⟩
    · exact hm
    · show 2 < _ * _ + _
      omega
  · rename_i hz
    rw [openBit_msb, hbit] at hz
    rw [hz] at hr
    xcut (.no g w)
    · exact ⟨hF.same, hH.toWalkS.wait_no, hS.ends hr⟩
    · exact hm
    · show 2 < _ * _ + _
      omega

set_option maxHeartbeats 4000000 in
include hk in
theorem r_stuck (g : St (KView.withEnv W)) (w : MW) (h : Handle) (L : List MV) (p : MF) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.stuck g w h L p) := by
  xenter hk
  obtain ⟨hF, hH, hS⟩ := hpre
  have h4 := word4_at hF.rbp
  have hr4 := h4.rd (n := 8) hF.rd (by decide)
  have hws := hF.len
  have h31 := hH.args.1
  have h13 := hH.r13
  have hdf := hF.df
  have hkept := hF.kept
  simp only [Cut.mem, MemF]
  xrun hk
  ·
    rename_i hz
    have h0 : L = [] := List.eq_nil_of_length_eq_zero (by rw [← h13, hz]; rfl)
    xcut (.yes g w)
    · exact ⟨hF.same, hH.toWalkS, hS.ends (stuck_shut (by rw [h0]; rfl))⟩
    · exact hm
    · show 2 < _ * _ + _
      omega
  · rename_i hz
    have hne := F11.StreamClosed.toNat_ne_of_beq (by decide) hz
    xcut (.stuckl g w h L p L.length)
    · refine ⟨hF.same, hH.regs, hH.frame, h13, by omega, Nat.le_refl _, ?_, hS⟩
      rw [Nat.sub_self, List.take_zero]; exact openBit_zero
    · exact hm
    · show _ * _ + (_ + _) < _ * _ + _
      omega

set_option maxHeartbeats 4000000 in
include hk in
theorem r_stuckl (g : St (KView.withEnv W)) (w : MW) (h : Handle) (L : List MV) (p : MF) (j : Nat) {npw : Nat} (hnp : npw ≤ np)
    (hpw : (propPwC W npw).Meets 0 (Kraken.Labels.label! "prop_pw")) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.stuckl g w h L p j) := by
  xenter hk
  obtain ⟨hF, hH, h11, hcx, h1, hj, hbit, hS⟩ := hpre
  have h31 := hH.args.1
  have hat := arg_at x.a.A hH.area.lv h11 hcx h1 (by omega)
  have hrd := hat.rd (n := 4) hF.rd (by decide)
  have hpl := place_at x.a.A hH.area.lv h11
  have hrp := hpl.rd (n := 8) hF.rd (by decide)
  have hltp : frameAt lv + 31 < g.ws.length := by rw [hF.len]; exact hpl.lt
  have hb := hH.bit hF.lt32 h1 hj
  have hlt : frameAt lv + (j - 1) < g.ws.length := by rw [hF.len]; exact hat.lt
  have hcx1 : (s.regs.rcx.toBitVec - 1#64).toNat = j - 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hdf := hF.df
  have hkept := hF.kept
  simp only [Cut.mem, MemF]
  xrun hk
  ·
    rename_i hz
    have hne := F11.StreamClosed.toNat_ne_of_beq (by decide) hz
    xcut (.stuckl g w h L p (j - 1))
    · refine ⟨hF.same, hH.regs, h11, hcx1, by omega, by omega, ?_, hS⟩
      rw [anyOpen_args h1 hj, ← hbit, ← hb]
      exact openBit_or _ _
    · exact hm
    · show _ * _ + (_ + _) < _ * _ + (_ + _)
      omega
  all_goals
    have hj1 : j = 1 := by
      have e : (1#64).toNat = 1 := rfl
      rw [← hcx, ← e]; exact congrArg BitVec.toNat (by assumption)
    subst hj1
    have ha := anyOpen_args h1 hj
    rw [Nat.sub_self, Nat.sub_zero, List.take_length, ← hbit, ← hb, ← openMsb_or] at ha
  ·
    rename_i hz
    xcut (.yes g w)
    · exact ⟨hF.same, hH.toWalkS, hS.ends (stuck_shut (ha.trans hz))⟩
    · exact hm
    · show 2 < _ * _ + _
      omega
  ·
    rename_i h0 hz
    obtain rfl := placeR_zero hH.place h0
    xcut (.q g w L .loop)
    · exact ⟨hF.same, hH.toArgS.regs, hS.asks (stuck_loop (ha.trans hz))⟩
    · exact hm
    · show 100 < _ * _ + _
      omega
  ·
    rename_i h0 hz
    have hp := placeR_ne hH.place h0
    have ho := ha.trans hz
    clear ha hz h0 hb hbit hcx1 hcx
    xcallK hpw with (KArgs.next (KView.withEnv W) x g.xi g.σ g.φ (⟨h⟩ : HE)) (frame := F1)
    case hmem => simp only [KAt]; xent
    case h14 => exact hF.r14
    case h15 => exact hF.r15
    case hregs => exact ⟨MajorIsProof.zext32 hH.rbx (hF.lt32 _ hH.live), hH.live⟩
    case hrep => exact hF.rep
    case hn => exact hF.fuel
    case htop => exact hF.fuel
    case hlo => exact hF.lim
    case hneed => exact hF.callee hnp
    case hacc => exact hF.kacc
    case hxacc => trivial
    case hdf => exact hF.df
    case harea => exact hF.area
    case hal => exact hF.al
    case hend =>
      intro ra' a' s' hg' hm'
      exact X86WP.Runs.done (Or.inl (out_end hg' hF.e14 hF.e15 hkept (MajorIsProof.end_any hm' (by xent))))
    case hret =>
      intro s1 o σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
      have hr := stuck_meet (L := L) (w := w) ho hp (known_run hm1)
      obtain ⟨hc1, hc2⟩ := code_ult (r := s1.regs.rax.toBitVec) (c := pwCode o) hres1 (MajorIsProof.pwCode_le o)
      have hF1 := hF.step hrep1 hgeo1 hext1 hφ1 hpk1 (s' := s)
      have hH1 := hH.keep hext1 (xi' := x1) (φ' := φ1) (s' := s)
      simp only [KAt]
      xrun hk
      ·
        rename_i hz
        rw [hc1] at hz
        have hz' := of_decide_eq_true hz
        rcases code_map o with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
        rw [h] at hr
        xcut (.no { g with σ := σ1, xi := x1, φ := φ1 } w)
        · exact ⟨hF1.same (hdf := hdf.symm), hH1.toWalkS.wait_no, hS.ends hr⟩
        · show m ⊨ MemF _ x R ra t _ s.regs.rsp.toBitVec
          simp only [MemF]
          xsep hm
        · show 2 < _ * _ + _
          omega
      ·
        rename_i hz
        rw [hc2] at hz
        have hz' := of_decide_eq_true hz
        rcases code_map o with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> try omega
        rw [h] at hr
        xcut (.proof { g with σ := σ1, xi := x1, φ := φ1 } w L p)
        · exact ⟨hF1.same (hdf := hdf.symm), hH1.toArgS.regs, by rintro rfl; exact hS.ends hr, by rintro rfl; exact hS.ends hr, hp⟩
        · show m ⊨ MemF _ x R ra t _ s.regs.rsp.toBitVec
          simp only [MemF]
          xsep hm
        · show 3 < _ * _ + _
          omega
      ·
        rename_i hz1 hz2
        rw [hc1] at hz1
        rw [hc2] at hz2
        have hz1' := of_decide_eq_false hz1
        have hz2' := of_decide_eq_false hz2
        rcases code_map o with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ <;> try omega
        rw [h] at hr
        xcut (.q { g with σ := σ1, xi := x1, φ := φ1 } w L p)
        · exact ⟨hF1.same (hdf := hdf.symm), hH1.toArgS.regs, hS.asks hr⟩
        · show m ⊨ MemF _ x R ra t _ s.regs.rsp.toBitVec
          simp only [MemF]
          xsep hm
        · show 100 < _ * _ + _
          omega

end Regions

end ConLecheX86.F2.Prove.F7.Mask
