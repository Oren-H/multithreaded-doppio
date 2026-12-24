import ConLecheX86.F2.Prove.F1.PsLines2AppH

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat (entry_n)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-! ## The six bytes `,"fn":` by a xor and a shift -/

omit [XHost] in
theorem low48 {a b : BitVec 64} : (a ^^^ b) <<< 16 = 0#64 ↔ a.toNat % 2 ^ 48 = b.toNat % 2 ^ 48 := by
  have e : ∀ y : BitVec 64, y.toNat % 2 ^ 48 = (y.setWidth 48).toNat := fun y => by rw [BitVec.toNat_setWidth]
  rw [e, e, ← BitVec.toNat_eq]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h' := congrArg (fun y => y.getLsbD (i + 16)) h
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h'
    simp only [BitVec.getLsbD_setWidth]
    have h1 : i + 16 < 64 := by omega
    have h2 : ¬ i + 16 < 16 := by omega
    simp only [h1, h2, decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel] at h'
    have h3 : decide (i < 48) = true := by simpa using hi
    rw [h3, Bool.true_and, Bool.true_and]
    revert h'
    cases a.getLsbD i <;> cases b.getLsbD i <;> simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h' := congrArg (fun y => y.getLsbD (i - 16)) h
    simp only [BitVec.getLsbD_setWidth] at h'
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    by_cases h16 : i < 16
    · simp [h16]
    · have h3 : decide (i - 16 < 48) = true := by simp; omega
      rw [h3, Bool.true_and, Bool.true_and] at h'
      rw [h']; simp

omit [XHost] in
theorem u8_eq (b : BitVec 8) (c : UInt8) : UInt8.ofBitVec b = c ↔ b.toNat = c.toNat := by
  rw [← UInt8.toNat_inj]; exact Iff.rfl

omit [XHost] in
theorem sum48 (a : BitVec 64) : a.toNat % 2 ^ 48 = byteAt a 0 + 2 ^ 8 * byteAt a 1 + 2 ^ 16 * byteAt a 2 + 2 ^ 24 * byteAt a 3 +
    2 ^ 32 * byteAt a 4 + 2 ^ 40 * byteAt a 5 := by
  unfold byteAt; generalize a.toNat = N; omega

omit [XHost] in
/-- The six bytes `,"fn":` stand at `o` exactly when the code's test is 0. -/
theorem kApp1_of {L : List (BitVec 8)} {o : Nat} (hL : o + 8 ≤ L.length) {d1 d2 : BitVec 8} :
    (win L o ^^^ fnW d1 d2) <<< 16 = 0#64 ↔ Win (bytesU L) o kApp1 := by
  have h0 := byteAt_win (L := L) (i := o) (k := 0) (by decide) hL
  have h1 := byteAt_win (L := L) (i := o) (k := 1) (by decide) hL
  have h2 := byteAt_win (L := L) (i := o) (k := 2) (by decide) hL
  have h3 := byteAt_win (L := L) (i := o) (k := 3) (by decide) hL
  have h4 := byteAt_win (L := L) (i := o) (k := 4) (by decide) hL
  have h5 := byteAt_win (L := L) (i := o) (k := 5) (by decide) hL
  have hf : ∀ k (hk : k < 8), byteAt (fnW d1 d2) k = ([0x2C#8, 0x22#8, 0x66#8, 0x6E#8, 0x22#8, 0x3A#8, d1, d2][k]'(by simpa using hk)).toNat :=
    fun k hk => byteAt_wob rfl hk
  have f0 := hf 0 (by decide); have f1 := hf 1 (by decide); have f2 := hf 2 (by decide)
  have f3 := hf 3 (by decide); have f4 := hf 4 (by decide); have f5 := hf 5 (by decide)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BitVec.toNat_ofNat] at f0 f1 f2 f3 f4 f5
  have hw : Win (bytesU L) o kApp1 ↔ (L[o + 0]'(by omega)).toNat = 44 ∧ (L[o + 1]'(by omega)).toNat = 34 ∧ (L[o + 2]'(by omega)).toNat = 102 ∧
      (L[o + 3]'(by omega)).toNat = 110 ∧ (L[o + 4]'(by omega)).toNat = 34 ∧ (L[o + 5]'(by omega)).toNat = 58 := by
    have e : (bytesU L).drop o = bytesU (L.drop o) := by rw [bytesU, bytesU, List.map_drop]
    have e6 : (L.drop o).take 6 = [L[o + 0]'(by omega), L[o + 1]'(by omega), L[o + 2]'(by omega), L[o + 3]'(by omega), L[o + 4]'(by omega), L[o + 5]'(by omega)] := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        have hi : i < 6 := by simpa using h2
        simp only [List.getElem_take, List.getElem_drop]
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    unfold Win
    rw [e, show kApp1.length = 6 from rfl, bytesU, ← List.map_take, e6]
    simp only [kApp1, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    simp only [u8_eq]
    exact Iff.rfl
  rw [low48, hw, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, sum48, sum48 (fnW d1 d2), f0, f1, f2, f3, f4, f5]
  have b0 := byteAt_lt (win L o) 0; have b1 := byteAt_lt (win L o) 1; have b2 := byteAt_lt (win L o) 2
  have b3 := byteAt_lt (win L o) 3; have b4 := byteAt_lt (win L o) 4; have b5 := byteAt_lt (win L o) 5
  clear hf h0 h1 h2 h3 h4 h5 f0 f1 f2 f3 f4 f5 hw
  generalize byteAt (win L o) 0 = x0 at *; generalize byteAt (win L o) 1 = x1 at *; generalize byteAt (win L o) 2 = x2 at *
  generalize byteAt (win L o) 3 = x3 at *; generalize byteAt (win L o) 4 = x4 at *; generalize byteAt (win L o) 5 = x5 at *
  constructor <;> intro h <;> omega

omit [XHost] in
/-- The first digit behind `,"fn":`. -/
theorem fn_d1 {L : List (BitVec 8)} {o : Nat} (hL : o + 8 ≤ L.length) {d1 d2 : BitVec 8} (h : win L o = fnW d1 d2) :
    L[o + 6]'(by omega) = d1 := by
  have h1 := byteAt_win (L := L) (i := o) (k := 6) (by decide) hL
  have h2 : byteAt (fnW d1 d2) 6 = d1.toNat := byteAt_wob rfl (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [← h1, h, h2]

/-- What stands behind the argument's id. -/
def ArF (chk : Bool) (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (P : List UInt8) (a : Nat) (s : MachineData) : Prop :=
  Ln LG room dc x t j p q g P s ∧ ArgOK P a ∧ a < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧ MCov q.ids p.st g.macc (exAt q.ids a).toNat ∧
    s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length) ∧
    s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 14) ∧
    (chk = true → Win (bytesU x.L) (off x.ls j + P.length) kApp1)

theorem ArF.same {chk : Bool} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {P : List UInt8} {a : Nat} {s s' : MachineData}
    (h : ArF chk LG room dc x t j p q g P a s) (hL : Ln LG room dc x t j p q g P s') (h1 : s'.regs.rsi = s.regs.rsi)
    (h2 : s'.regs.rdx = s.regs.rdx) (h3 : s'.regs.rdi = s.regs.rdi) : ArF chk LG room dc x t j p q g P a s' :=
  ⟨hL, h.2.1, h.2.2.1, by rw [h1]; exact h.2.2.2.1, h.2.2.2.2.1, by rw [h2]; exact h.2.2.2.2.2.1, by rw [h3]; exact h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- `ps_lines__app_mk`: the whole line is read as the application of the next id, `rbx` is the next line. -/
def AppMkH (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (a f : Nat) (s : MachineData), LoopCore LG room dc x t j p q g s → ∀ hj : j < x.ls.length,
    lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a) → (12 ≤ x.ls[j].length + 1 ∧ x.ls[j].length + 1 ≤ 192) →
    a < p.exprs.size → f < p.exprs.size → s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 → s.regs.rdi.toBitVec = (exAt q.ids f).setWidth 64 → Cov2 p q g a f →
    s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) → MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn →
    LoopCnt x j q g → Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__app_mk") s T

/-! ## One id on -/

omit [XHost] in
/-- The last byte of an id's image is a digit. -/
theorem Due.top {n N : Nat} {r : BitVec 64} (h : Due n N r) (h3 : 3 ≤ n) : 48 ≤ byteAt r 7 ∧ byteAt r 7 ≤ 57 := by
  cases h with
  | img pre hpre h1 h2 h =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨q, a, b, c, hN, ha, hb, hc⟩ := dig3_ex N
    have hu := imgW_upper hpre hN ha hb hc
    rw [h, hu.2.2.1]; omega
  | dead h3 h4 h5 h6 h7 => exact h7

omit [XHost] in
theorem ult_nat {r : BitVec 64} {c : Nat} (hc : c < 2 ^ 64) : r.ult (BitVec.ofNat 64 c) = true ↔ r.toNat < c := by
  rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

omit [XHost] in
/-- One more in the last byte, without a carry. -/
theorem add_one7 {r : BitVec 64} (h : r.toNat < 2 ^ 64 - 2 ^ 56) :
    (r + 72057594037927936#64).toNat = r.toNat + 72057594037927936 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 72057594037927936 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

omit [XHost] in
theorem ult_of_add {r : BitVec 64} (h7 : byteAt r 7 ≤ 57) (h : (r + 72057594037927936#64).ult 4179340454199820288#64 = true) :
    r.ult 4107282860161892352#64 = true := by
  have hr := r.isLt
  have h8 : r.toNat < 58 * 2 ^ 56 := by
    unfold byteAt at h7
    rw [show 2 ^ (8 * 7) = 72057594037927936 from rfl] at h7
    generalize r.toNat = N at *
    omega
  rw [ult_nat (by decide), add_one7 (by omega)] at h
  rw [ult_nat (by decide)]; omega

omit [XHost] in
theorem ult_not_add {r : BitVec 64} (h : (r + 72057594037927936#64).ult 4179340454199820288#64 = false) :
    r.ult 4107282860161892352#64 = false := by
  cases hc : r.ult 4107282860161892352#64 with
  | false => rfl
  | true =>
    exfalso
    rw [ult_nat (by decide)] at hc
    have h' : (r + 72057594037927936#64).ult 4179340454199820288#64 = true := by
      rw [ult_nat (by decide), add_one7 (by omega)]; omega
    rw [h'] at h; exact Bool.noConfusion h

omit [XHost] in
/-- **One id on when the last digit is no nine**, whatever is known. -/
theorem MidSt.one {N : Nat} {r : BitVec 64} {o : BitVec 32} {ie fn : BitVec 64} (h : MidSt N r o ie fn)
    (hu : (r + 72057594037927936#64).ult 4179340454199820288#64 = true) : PredSt (N + 1) r (r + 72057594037927936#64) o ie fn := by
  cases h with
  | none h13 ho hi hf =>
    refine .none h13 ?_ ho hi hf
    have e : (r + 72057594037927936#64).toNat % 256 = r.toNat % 256 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 72057594037927936 < 2 ^ 64), Nat.mod_mod_of_dvd _ (by decide),
        show 72057594037927936 = 256 * 281474976710656 from rfl, Nat.add_mul_mod_self_left]
    rw [e]; exact h13
  | live n d1 d2 h3 h9 ho hi hf hd h1 =>
    exact MidSt.step (.live n d1 d2 h3 h9 ho hi hf hd h1) (nextImg_one (ult_of_add (hd.top h3).2 hu))

omit [XHost] in
/-- **One id on when the last digit is no nine**, for a live image. -/
theorem LiveN.one {n N : Nat} {r : BitVec 64} {g : Rd} (h : LiveN n N r g) (h3 : 3 ≤ n) (hu : (r + 72057594037927936#64).ult 4179340454199820288#64 = true) :
    LiveN n (N + 1) (r + 72057594037927936#64) g := by
  obtain ⟨d1, d2, a1, a2, a3, a4, a5, a6, a7⟩ := h
  have hr := nextImg_one (ult_of_add (a6.top h3).2 hu)
  exact ⟨d1, d2, a1, a2, a3, a4, fun h => by have := a5 h; omega, a6.next h3 hr, fun hn => by subst hn; rw [a7 rfl]; exact (first9_congr (a6.first_nine hr)).symm⟩

end ConLecheX86.F2.Prove.F1.PsLines2
