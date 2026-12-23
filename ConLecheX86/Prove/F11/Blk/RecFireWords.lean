import ConLecheX86.Prove.F11.Blk.InstallIBFrame
import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Prove.F11.Tbl.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.RecFireWords

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

/-- Eight owned bytes are a word. -/
theorem region8_word (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ w : BitVec 64, (a ↦₆₄ w) := by
  intro h hh
  rw [memRegion_holds (by decide)] at hh
  obtain ⟨bs, hbl, rfl⟩ := hh
  obtain ⟨w, hw⟩ := bytesW_W64_surj bs hbl
  refine ⟨w, ?_⟩
  show (a ↦₆₄ w).holds _
  rw [pointsTo64_eq, ← bytesW_W64, hw]
  exact pointsToBytes_holds.mpr ⟨by omega, rfl⟩

/-- `8 n` owned bytes are `n` words. -/
theorem region_words (a : BitVec 64) (n : Nat) (hn : 8 * n ≤ 2 ^ 64) :
    memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws) := by
  induction n generalizing a with
  | zero =>
    intro h hh
    refine ⟨[], ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨rfl, ?_⟩
    rw [pointsToWords64_nil]
    rw [Nat.mul_zero, memRegion_zero] at hh
    exact hh
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, memRegion_split a 8 _ (by omega)]
    intro h hh
    obtain ⟨h1, h2, hd, rfl, h1p, h2p⟩ := hh
    obtain ⟨w, hw⟩ := region8_word a h1 h1p
    obtain ⟨ws, hws⟩ := ih (a + BitVec.ofNat 64 8) (by omega) h2 h2p
    dsimp only at hws
    rw [pure_sepConj] at hws
    refine ⟨w :: ws, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨by simp [hws.1], ?_⟩
    rw [pointsToWords64_cons]
    exact ⟨h1, h2, hd, rfl, hw, hws.2⟩

/-- The low u32 of a word, as a field. -/
theorem lo32_fld (ws : List (BitVec 64)) (j : Nat) : (lo32 ws j).toNat = Store.fld (ws.getD j 0#64) 0 32 := by
  simp [lo32, Store.fld, BitVec.toNat_setWidth]

/-- The high u32 of a word, as a field. -/
theorem hi32_fld (ws : List (BitVec 64)) (j : Nat) : (hi32 ws j).toNat = Store.fld (ws.getD j 0#64) 32 32 := by
  simp [hi32, Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The u32 at index `i` of a run of words (`F11.u32At`) is the u32 `m` of the list at word `p`
(`Env.u32At`) when `i = 2 p + m`. -/
theorem u32At_env (ws : List (BitVec 64)) (p m i : Nat) (hi : i = 2 * p + m) :
    (ConLecheX86.Prove.F11.u32At ws i).toNat = ConLecheX86.Prove.Env.u32At ws p m := by
  subst hi
  unfold ConLecheX86.Prove.F11.u32At ConLecheX86.Prove.Env.u32At
  have e1 : (2 * p + m) / 2 = p + m / 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have e2 : (2 * p + m) % 2 = 0 := by omega
    rw [if_pos e2, lo32_fld, e1, h]
    all_goals rfl
  · have e2 : ¬ (2 * p + m) % 2 = 0 := by omega
    rw [if_neg e2, hi32_fld, e1, h]
    all_goals rfl

/-- **`FireAt`'s record is `FireIn`'s** (the same words; the u32 layout read as fields). -/
theorem fireIn_of_fireAt {b : Blk} {R : RO} {W : WR} {F : BitVec 64} {lv ps : List Handle}
    {fw : List (BitVec 64)} (hrun : RunIn b R W F fw) (h : FireAt (.nested lv ps) fw) :
    FireIn b R W F (.nested lv ps) := by
  simp only [FireAt] at h
  obtain ⟨h0, h1, hl, hpc, hp, hlen⟩ := h
  refine ⟨fw, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ConLecheX86.Prove.Env.listWords]; omega
  · have e := lo32_fld fw 0
    rw [h0] at e
    simp only [Store.fld, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.div_one, Nat.pow_zero] at e ⊢
    omega
  · rw [← hi32_fld]; exact h1
  · intro i hi
    rw [← u32At_env fw 1 i (2 + i) (by omega)]
    exact hl i hi
  · refine ⟨?_, ?_, ?_⟩
    · simp only [ConLecheX86.Prove.Env.listWords]; omega
    · rw [← u32At_env fw (1 + (lv.length + 1) / 2) 0 (2 + 2 * ((lv.length + 1) / 2)) (by omega)]
      exact hpc
    · intro i hi
      rw [← u32At_env fw (1 + (lv.length + 1) / 2) (i + 1) (2 + 2 * ((lv.length + 1) / 2) + 1 + i)
        (by omega)]
      exact hp i hi

variable [XHost]

theorem rfOut_words {x : Tbl.RfA} {fv : RecRuleFireH} {st : MachineData} {rt rt1 : BitVec 64} (b : Blk) (R : RO)
    (hres : fv = .plain → st.regs.rax.toBitVec = 0#64) (hnl : ∀ lv, fv ≠ .levels lv)
    (hal : rt.toNat % 8 = 0) (hal1 : rt1.toNat % 8 = 0) (hle : rt.toNat ≤ rt1.toNat) (hpos : 0 < rt.toNat)
    (hal8 : ∀ lv ps, fv = .nested lv ps → st.regs.rax.toBitVec.toNat % 8 = 0) :
    Tbl.rfOut x fv st rt rt1 ⊢ ∃∗ nw : List (BitVec 64), ∃∗ Wn : WR,
      ⌜WRLay rt Wn nw ∧ rt.toNat + 8 * nw.length = rt1.toNat ∧
        ((st.regs.rax.toBitVec = 0#64 ∧ fv = .plain) ∨
          (st.regs.rax.toBitVec ≠ 0#64 ∧ FireIn b R Wn st.regs.rax.toBitVec fv))⌝ ∗
        (rt ↦₆₄* nw) := by
  have hrt1 := rt1.isLt
  cases fv with
  | plain =>
    simp only [Tbl.rfOut]
    have hk : rt1.toNat - rt.toNat = 8 * ((rt1.toNat - rt.toNat) / 8) := by omega
    rw [hk]
    refine entails_trans (region_words rt _ (by omega)) (sepExists_elim (fun ws => pure_elim (fun hl => ?_)))
    have hlay : WRLay rt [(rt, ws)] ws := by
      show rt = rt ∧ ∃ tl, ws = ws ++ tl ∧ WRLay (rt + BitVec.ofNat 64 (8 * ws.length)) [] tl
      exact ⟨rfl, [], by simp, rfl⟩
    refine entails_trans ?_ (sepExists_intro ws)
    refine entails_trans ?_ (sepExists_intro [(rt, ws)])
    exact pure_intro ⟨hlay, by omega, Or.inl ⟨hres rfl, trivial⟩⟩
  | levels lv => exact absurd rfl (hnl lv)
  | nested lv ps =>
    have ha8 := hal8 lv ps rfl
    have hr := st.regs.rax.toBitVec.isLt
    simp only [Tbl.rfOut, RoomWith]
    refine pure_elim (fun hroom => ?_)
    obtain ⟨h1, h2⟩ := hroom
    have hk1 : st.regs.rax.toBitVec.toNat - rt.toNat =
        8 * ((st.regs.rax.toBitVec.toNat - rt.toNat) / 8) := by omega
    have hfb : fireBytes (.nested lv ps) % 8 = 0 := by simp only [fireBytes]; omega
    have hk2 : rt1.toNat - (st.regs.rax.toBitVec.toNat + fireBytes (.nested lv ps)) =
        8 * ((rt1.toNat - (st.regs.rax.toBitVec.toNat + fireBytes (.nested lv ps))) / 8) := by omega
    rw [hk1, hk2]
    refine entails_trans (sepConj_mono (region_words _ _ (by omega))
      (sepConj_mono_right (region_words _ _ (by omega)))) ?_
    intro h hh
    obtain ⟨m1, m23, hd, rfl, ⟨ws1, hws1⟩, hbc⟩ := hh
    obtain ⟨m2, m3, hd2, rfl, ⟨fw, hfw⟩, ⟨ws2, hws2⟩⟩ := hbc
    dsimp only at hws1 hfw hws2
    rw [pure_sepConj] at hws1 hfw hws2
    obtain ⟨hl1, hws1⟩ := hws1
    obtain ⟨⟨hfa, -⟩, hfw⟩ := hfw
    obtain ⟨hl2, hws2⟩ := hws2
    have hfl : 8 * fw.length = fireBytes (.nested lv ps) := by
      have hfa' := hfa
      simp only [FireAt] at hfa'
      simp only [fireBytes]
      omega
    have e1 : rt + BitVec.ofNat 64 (8 * ws1.length) = st.regs.rax.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have e2 : st.regs.rax.toBitVec + BitVec.ofNat 64 (8 * fw.length) =
        st.regs.rax.toBitVec + BitVec.ofNat 64 (fireBytes (.nested lv ps)) := by rw [hfl]
    have hlay : WRLay rt [(rt, ws1), (st.regs.rax.toBitVec, fw),
        (st.regs.rax.toBitVec + BitVec.ofNat 64 (fireBytes (.nested lv ps)), ws2)] (ws1 ++ (fw ++ ws2)) := by
      show rt = rt ∧ ∃ tl, ws1 ++ (fw ++ ws2) = ws1 ++ tl ∧
        WRLay (rt + BitVec.ofNat 64 (8 * ws1.length)) [(st.regs.rax.toBitVec, fw),
          (st.regs.rax.toBitVec + BitVec.ofNat 64 (fireBytes (.nested lv ps)), ws2)] tl
      refine ⟨rfl, fw ++ ws2, rfl, ?_⟩
      show st.regs.rax.toBitVec = rt + BitVec.ofNat 64 (8 * ws1.length) ∧ ∃ tl, fw ++ ws2 = fw ++ tl ∧
        WRLay (rt + BitVec.ofNat 64 (8 * ws1.length) + BitVec.ofNat 64 (8 * fw.length))
          [(st.regs.rax.toBitVec + BitVec.ofNat 64 (fireBytes (.nested lv ps)), ws2)] tl
      refine ⟨e1.symm, ws2, rfl, ?_⟩
      show _ = _ ∧ ∃ tl, ws2 = ws2 ++ tl ∧ WRLay _ [] tl
      refine ⟨by rw [e1, e2], [], by simp, rfl⟩
    have hrun : RunIn b R [(rt, ws1), (st.regs.rax.toBitVec, fw),
        (st.regs.rax.toBitVec + BitVec.ofNat 64 (fireBytes (.nested lv ps)), ws2)] st.regs.rax.toBitVec fw := by
      unfold RunIn
      exact Or.inr (Or.inr ⟨(st.regs.rax.toBitVec, fw), by simp, 0, by simp, by simp, by simp⟩)
    have hne : st.regs.rax.toBitVec ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine ⟨ws1 ++ (fw ++ ws2), [(rt, ws1), (st.regs.rax.toBitVec, fw),
      (st.regs.rax.toBitVec + BitVec.ofNat 64 (fireBytes (.nested lv ps)), ws2)], ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨⟨hlay, by simp only [List.length_append]; omega, Or.inr ⟨hne, fireIn_of_fireAt hrun hfa⟩⟩, ?_⟩
    rw [IIns.words64_append, IIns.words64_append, e1, e2]
    exact ⟨m1, m2.union m3, hd, rfl, hws1, m2, m3, hd2, rfl, hfw, hws2⟩

theorem rfOut_al8 {x : Tbl.RfA} {fv : RecRuleFireH} {st : MachineData} {rt rt1 : BitVec 64} :
    Tbl.rfOut x fv st rt rt1 ⊢
      ⌜∀ lv ps, fv = .nested lv ps → st.regs.rax.toBitVec.toNat % 8 = 0⌝ ∗ Tbl.rfOut x fv st rt rt1 := by
  cases fv with
  | plain => exact pure_intro (by intro _ _ h; cases h)
  | levels lv => exact pure_intro (by intro _ _ h; cases h)
  | nested lv ps =>
    intro h hh
    rw [pure_sepConj]
    refine ⟨fun _ _ _ => ?_, hh⟩
    simp only [Tbl.rfOut, RoomWith] at hh
    rw [pure_sepConj] at hh
    obtain ⟨-, hh⟩ := hh
    obtain ⟨m1, m23, -, -, -, hbc⟩ := hh
    obtain ⟨m2, m3, -, -, ⟨fw, hfw⟩, -⟩ := hbc
    dsimp only at hfw
    rw [pure_sepConj] at hfw
    exact hfw.1.2

end ConLecheX86.Prove.F11.Blk.RecFireWords
