import ConLecheX86.Hand.Prove.F1.PsLinesCopy
import ConLecheX86.Hand.Prove.F1.PsLinesPred627

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsLines (Win)
open ConLecheX86.Prove.F1.PsNat (NatRes dist parse_pos parse_negzero val_lt val_succ digits_le_lf isD_of_ult
  not_isD_of_ult digit_val step_val not_isDigit_of entry_n)
open ConLecheX86.Prove.F1.PfNat (NilRes nilAddr low8_eq_minus_iff)

namespace ConLecheX86.Hand.Prove.F1.PsLinesBodyHit

open ConLecheX86.Hand.Prove.F1.PsLinesCopy
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digits8 enc8 enc8_low enc8_succ bytes_of_enc8 NumOrHit HitN
  HitN.of8 lf_not_mem_take8)
open ConLecheX86.Hand.Prove.F1.PsLinesPred627 (Pred PredW)

variable [XHost]

/-! ## The word of `w - d` -/

omit [XHost] in
/-- With the last digit of `w` at least `d`, `enc8 w - d` is the word of `w - d`. -/
theorem enc8_sub {w : Nat} : ∀ {d : Nat}, d ≤ w % 10 → enc8 w - BitVec.ofNat 64 d = enc8 (w - d)
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := enc8_sub (w := w) (d := d) (by omega)
    have h1 : (w - (d + 1)) % 10 ≠ 9 := by omega
    have h2 := enc8_succ h1
    rw [show w - (d + 1) + 1 = w - d by omega] at h2
    rw [← h2] at ih
    bv_omega

omit [XHost] in
/-- A hit at a body (`r13`'s low byte at least `'0' + d`, `1 ≤ d ≤ 9`): the eight bytes whose swap equals `r13 - d`
are the digits of `r12 - d`, a number of eight digits. -/
theorem Pred.hitSub {r12 r13 : BitVec 64} (h : Pred r12 r13) {d : Nat} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hlow : 48 + d ≤ (BitVec.setWidth 8 r13).toNat) {bs : List (BitVec 8)} (hb : bs.length = 8)
    (heq : X86WP.bswap64 (wordOfBytes .W64 bs) = r13 - BitVec.ofNat 64 d) :
    ∃ w, 10 ^ 7 ≤ w ∧ w < 10 ^ 8 ∧ r12 - BitVec.ofNat 64 d = BitVec.ofNat 64 w ∧ bytesU bs = digits8 w := by
  rcases h with ⟨-, h48⟩ | ⟨w, h1, h2, h12, h13⟩
  · rw [h48] at hlow
    simp only [BitVec.toNat_ofNat] at hlow
    omega
  · have hlo := congrArg BitVec.toNat (enc8_low w)
    rw [← h13, BitVec.toNat_ofNat] at hlo
    have hdw : d ≤ w % 10 := by omega
    refine ⟨w - d, by omega, by omega, ?_, bytes_of_enc8 hb ?_⟩
    · rw [h12]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · rw [heq, h13]
      exact enc8_sub hdw

/-! ## At the copy's join: a number or a hit -/

/-- At the join of the body's copy, at the field `A`: in `rax` and `rdx` a number of `n` bytes that con-leche
reads there or the prediction's hit (`NumOrHit`), or `pf_nat`'s nil return. -/
def RetH (A : LineArgs) (s : MachineData) : Prop :=
  (∃ n v, s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 n ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 v ∧
    v < 10 ^ 19 ∧ n ≤ A.L.length ∧ 0x0A#8 ∉ A.L.take n ∧ NumOrHit A.L n v) ∨
  NilRes A s.regs.rax.toBitVec s.regs.rdx.toBitVec

/-- What the copy returns is a value of `RetH`. -/
theorem RetH.of_ret {A : LineArgs} {s : MachineData} (h : RetP A s) : RetH A s := by
  rcases h with ⟨n, v, h1, h2, h3, h4, h5, h6⟩ | h
  · exact Or.inl ⟨n, v, h1, h2, h3, h4, h5, Or.inl h6⟩
  · exact Or.inr h

/-- The body's hit: `rax = r12 - d`, `rdx` eight bytes after the field. -/
theorem RetH.hit {A : LineArgs} {s : MachineData} (hP : Pred s.regs.r12.toBitVec s.regs.r13.toBitVec) {d : Nat}
    (hd1 : 1 ≤ d) (hd9 : d ≤ 9) (hlow : 48 + d ≤ (BitVec.setWidth 8 s.regs.r13.toBitVec).toNat)
    (h8 : 8 ≤ A.L.length)
    (heq : X86WP.bswap64 (wordOfBytes .W64 (A.L.take 8)) = s.regs.r13.toBitVec - BitVec.ofNat 64 d)
    (hdx : s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 8)
    (hax : s.regs.rax.toBitVec = s.regs.r12.toBitVec - BitVec.ofNat 64 d) : RetH A s := by
  obtain ⟨w, h1, h2, hw, hb⟩ := Pred.hitSub hP hd1 hd9 hlow (by simp only [List.length_take]; omega) heq
  exact Or.inl ⟨8, w, hdx, hax.trans hw, by omega, h8, lf_not_mem_take8 hb, Or.inr (HitN.of8 hb h1 h2)⟩

omit [XHost] in
/-- A window whose first byte is not LF: the byte of `L` there is not LF. -/
theorem nlf_win {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (ho : o < L.length) (h : Win (bytesU L) o c)
    (hc : 0 < c.length) (hb : (c[0]'hc).toNat ≠ 10) : L[o]'ho ≠ 0x0A#8 := by
  unfold Win at h
  have e := congrArg (fun l => l[0]?) h
  simp only [List.getElem?_take, hc, ite_true, List.getElem?_drop, Nat.add_zero, bytesU, List.getElem?_map,
    List.getElem?_eq_getElem ho, List.getElem?_eq_getElem hc, Option.map_some, Option.some.injEq] at e
  have e2 := congrArg UInt8.toNat e
  simp only [UInt8.toNat_ofBitVec] at e2
  intro hl
  rw [hl] at e2
  exact hb (by rw [← e2]; rfl)

omit [XHost] in
/-- A window of the lines at offset `O + i` is a window of the field `L.drop O` at `i`. -/
theorem win_drop {L : List (BitVec 8)} {O i : Nat} {c : List UInt8} (h : Win (bytesU L) (O + i) c) :
    Win (bytesU (L.drop O)) i c := by
  unfold Win at h ⊢
  rw [ConLecheX86.Prove.F1.PsLines.bytesU_drop, List.drop_drop]
  exact h

omit [XHost] in
/-- A number or a hit followed by a window whose first byte is no digit and no LF is a number con-leche reads. -/
theorem resolve_win {L : List (BitVec 8)} {n v : Nat} (hnh : NumOrHit L n v) (hlen : n < L.length)
    {c : List UInt8} (hw : Win (bytesU L) n c) (hc : 0 < c.length)
    (hb : (c[0]'hc).toNat < 0x30 ∨ 0x39 < (c[0]'hc).toNat) (hb10 : (c[0]'hc).toNat ≠ 10) :
    ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n) :=
  PsLinesPredict.NumOrHit.resolve hnh hlen (not_isDigit_of (nd_win hlen hw hc hb)) (nlf_win hlen hw hc hb10)

/-! ## The copy's head after its first load -/

/-- The head of a copy without its first instruction (the load of the eight bytes at `rdi` into `rax`). -/
def headL (ℓ : CLabs) : Program := (headT ℓ).drop 1

/-- `head_wpS` from the state after the load: `rax` holds the field's first eight bytes. -/
theorem headL_wpS (ℓ : CLabs) (A : LineArgs) {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (hdi : s.regs.rdi.toBitVec = A.p) (hinv : LineInv A.L) (hrA : X86WP.RdOK A.p A.L.length)
    (hax : s.regs.rax.toBitVec = wordOfBytes .W64 (A.L.take 8))
    (hlong : ∀ s', Fr s s' → LongP A s' → ExitS E (Kraken.Labels.label! ℓ.long) s' M)
    (hnd : ∀ s', Fr s s' → NoDigP A s' → ExitS E (Kraken.Labels.label! ℓ.nodigit) s' M)
    (hz : ∀ s', Fr s s' → ZeroP A s' → ExitS E (Kraken.Labels.label! ℓ.zero) s' M)
    (hfall : ∀ s', Fr s s' → NatRes A s'.regs.rax.toBitVec s'.regs.rdx.toBitVec → wpS rest Q E s' M) :
    wpS (headL ℓ ++ rest) Q E s M := by
  have hinv' := hinv
  obtain ⟨⟨e, he, hlenA⟩, hL64⟩ := hinv'
  have h8 : 8 ≤ A.L.length := by omega
  simp only [headL, headT, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  xstep 7
  rw [hax]
  rw [show wordOfBytes Width.W64 (List.take 8 A.L) ^^^ 3472328296227680304#64 = xw A.L from rfl, ← mk.eq_1]
  xstep 9
  ·
    rename_i hmz
    exact hlong _ (by fr_rfl) ⟨hdi, hinv, hrA, h8, rfl, (mk_eq_zero_iff h8).1 hmz⟩
  ·
    rename_i hm0 _ _ h7
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    have hn0 : n = 0 := (pos_zero (pos_bswap_mk h8 hn hd hnd')).1 h7
    subst hn0
    exact hnd _ (by fr_rfl) ⟨hdi, hinv, hrA, h8, rfl, hnd'⟩
  ·
    rename_i hm0 _ _ h7 _ hz0
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    have hp := pos_bswap_mk h8 hn hd hnd'
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
      · exact h
    exact hz _ (by fr_rfl) ⟨hdi, hinv, hrA, h8, (low8_eq_zero_iff h8).1 hz0, n, hn, hn1, hd, hnd', zero32 hp hn⟩
  ·
    rename_i hm0 _ _ h7 _ hz0 _ _
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    have hp := pos_bswap_mk h8 hn hd hnd'
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
      · exact h
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [(low8_eq_zero_iff h8).2 h] at hz0
      exact absurd hz0 (by decide)
    generalize BitVec.setWidth 32 (63#64 - (X86WP.bswap64 (mk A.L)).clz) ^^^ 63#32 = E0 at hp h7 ⊢
    rw [advance8 hp hn]
    xstep 3
    rw [shift_count8 hp hn1 hn]
    xstep 11
    rw [← Swar.fold.eq_1, fold_short h8 hn1 hn hd]
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := n) hn1 (by omega) hd hnd' (Or.inl h0)
    have hlt : val A.L n < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    refine hfall _ (by fr_rfl) ⟨n, val A.L n, ?_, rfl, hlt, by omega, hnolf, hparse⟩
    show s.regs.rdi.toBitVec + BitVec.ofNat 64 n = A.p + BitVec.ofNat 64 n
    rw [hdi]
  ·
    rename_i hm0
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    exact bswap_mk_ne h8 hn hd hnd'

end ConLecheX86.Hand.Prove.F1.PsLinesBodyHit
