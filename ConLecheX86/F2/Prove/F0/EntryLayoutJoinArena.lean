import ConLecheX86.F2.Prove.F0.EntryLayoutJoinSlices

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb xOf logOf cellsAt hotLimit)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgPairM lgT2M lgT1M limOf)
open ConLecheX86.F2.Prove.F0.LayoutCapM
open ConLecheX86.F2.Prove.F0.LayoutJoinM

namespace ConLecheX86.F2.Prove.F0.LayoutJoin

theorem sB_cmova_toNat (M Y : BitVec 64) : (if M.ult Y = true then M else Y).toNat = min Y.toNat M.toNat := by
  cases hb : M.ult Y
  · have : ¬ M.toNat < Y.toNat := of_decide_eq_false hb
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have : M.toNat < Y.toNat := of_decide_eq_true hb
    simp only [↓reduceIte]
    omega

/-- `andq $-2`: clearing bit 0 is a shift right and back. -/
theorem sB_and_m2_eq (v : BitVec 64) : v &&& 18446744073709551614#64 = (v >>> 1) <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have key : ∀ k : Fin 64, (18446744073709551614#64).getLsbD k.val = decide (k.val ≠ 0) := by decide
  have hc : (18446744073709551614#64).getLsbD i = decide (i ≠ 0) := key ⟨i, hi⟩
  rw [BitVec.getLsbD_and, hc, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases i with _ | j
  · simp
  · have e : 1 + (j + 1 - 1) = j + 1 := by omega
    rw [e]; simp [hi]

/-- `andq $-2`, as numbers: rounded down to an even count. -/
theorem sB_and_m2_toNat (v : BitVec 64) : (v &&& 18446744073709551614#64).toNat = v.toNat / 2 * 2 := by
  rw [sB_and_m2_eq]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-- The arena's units as numbers: at most `C_ARENA_WORDS`. -/
theorem sB_words_le {L : Nat} : smArenaWords L ≤ C_ARENA_WORDS := by
  unfold smArenaWords
  omega

/-- The arena's units (the text's `W_ARENA_SM = (8 << 27) + 9193914368`, the shift `EL_UNIT_SHIFT`, the cap
`C_ARENA_WORDS`, then `andq $-2`). -/
theorem sB_arena_eq {L : Nat} (h1 : W_SMALL_MIN ≤ L) (h2 : L < 2 ^ 64) :
    ((if (4294967296#64).ult ((BitVec.ofNat 64 L - 10267656192#64) >>> 2) = true then 4294967296#64
      else (BitVec.ofNat 64 L - 10267656192#64) >>> 2) &&& 18446744073709551614#64) = nb (smArenaWords L) := by
  have h2' : L < 18446744073709551616 := h2
  simp only [W_SMALL_MIN] at h1
  have e : ((BitVec.ofNat 64 L - 10267656192#64) >>> 2).toNat = (L - 10267656192) / 4 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [sB_and_m2_toNat, sB_cmova_toNat, e]
  simp only [nb, BitVec.toNat_ofNat]
  unfold smArenaWords
  simp only [W_ARENA_SM, EL_UNIT_SHIFT, C_ARENA_WORDS]
  omega

/-- A subtraction that does not wrap. -/
theorem sB_nb_sub {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) : nb a - nb b = nb (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb' : b < 2 ^ 64 := Nat.lt_of_le_of_lt hb ha
  have hab : a - b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  simp only [nb, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb',
    Nat.mod_eq_of_lt hab]
  omega

/-- The arena is whole exactly when the word `A` is `C_ARENA_WORDS`'s. -/
theorem sB_whole_iff (L : Nat) : nb (smArenaWords L) = 4294967296#64 ↔ smArenaWords L = 4294967296 := by
  have hw : smArenaWords L ≤ 4294967296 := sB_words_le
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simp only [nb, BitVec.toNat_ofNat] at h'
    omega
  · intro h; rw [h]

/-- The arena has `C_IDMAP_BIG_MIN` units or more exactly when the word `A` is not below it. -/
theorem sB_big_iff (L : Nat) : (nb (smArenaWords L)).ult 2936012800#64 = false ↔ 2936012800 ≤ smArenaWords L := by
  have hw : smArenaWords L ≤ 4294967296 := sB_words_le
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
  simp only [nb, BitVec.toNat_ofNat]
  omega

/-- The entries of the id maps: the `cmovaeq`. -/
theorem sB_idmap_eq (L : Nat) :
    (if (nb (smArenaWords L)).ult 2936012800#64 = false then 536870912#64 else 134217728#64) = nb (smIdmap L) := by
  rcases smIdmap_cases L with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
  · rw [if_pos ((sB_big_iff L).2 (by omega)), h2]
  · rw [if_pos ((sB_big_iff L).2 h1.1), h2]
  · rw [if_neg (fun h => absurd ((sB_big_iff L).1 h) (by omega)), h2]

/-- The bound on the parse's room: the `cmoveq`. -/
theorem sB_room_eq (L : Nat) :
    (if nb (smArenaWords L) = 4294967296#64 then 4294967296#64 else 1258291200#64) = nb (smRoomMax L) := by
  rcases smIdmap_cases L with ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩
  · rw [if_pos ((sB_whole_iff L).2 h1), h2]
  · rw [if_neg (fun h => absurd ((sB_whole_iff L).1 h) (by omega)), h2]
  · rw [if_neg (fun h => absurd ((sB_whole_iff L).1 h) (by omega)), h2]

/-- The units of the three id maps and HOISTIX: `(12 I + C_HOISTIX_SM) >> EL_UNIT_SHIFT`. -/
theorem sB_top_eq (L : Nat) :
    ((nb (smIdmap L) + nb (smIdmap L) * 2#64) <<< 2 + 268435456#64) >>> 2 = nb (smTopBytes L / 2 ^ EL_UNIT_SHIFT) := by
  rcases smIdmap_cases L with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ <;> rw [h1, h2] <;> decide

/-- The parse's room: `min (A - R >> EL_UNIT_SHIFT) Z`, no wrap. -/
theorem sB_limit_eq {L : Nat} (h1 : W_SMALL_MIN ≤ L) :
    (if (nb (smRoomMax L)).ult (nb (smArenaWords L) - nb (smTopBytes L / 2 ^ EL_UNIT_SHIFT)) = true then nb (smRoomMax L)
      else nb (smArenaWords L) - nb (smTopBytes L / 2 ^ EL_UNIT_SHIFT)) = nb (smArenaLimit L) := by
  have hr := smTop_le_words h1
  have hw : smArenaWords L ≤ 4294967296 := sB_words_le
  have hz : smRoomMax L ≤ 4294967296 := by
    rcases smIdmap_cases L with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> rw [h] <;> decide
  unfold smArenaLimit
  obtain ⟨T, hT⟩ : ∃ T, smTopBytes L / 2 ^ EL_UNIT_SHIFT = T := ⟨_, rfl⟩
  rw [hT] at hr ⊢
  rw [sB_nb_sub hr (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [sB_cmova_toNat]
  simp only [nb, BitVec.toNat_ofNat]
  omega

/-- The arena limit's second word (`subq $3`): `smArenaLimit L - 3`, no wrap. -/
theorem sB_app_eq {L : Nat} (h1 : W_SMALL_MIN ≤ L) :
    nb (smArenaLimit L) - 3#64 = nb (smArenaLimit L - 3) := by
  have h := (smTop_fits h1).2
  have hw : smArenaWords L ≤ 4294967296 := sB_words_le
  have hl := (smTop_fits h1).1
  exact sB_nb_sub (b := 3) (by omega) (by omega)

/-- A base `W' + c` plus `4 * a`: `W' + (c + 4 * a)`. -/
theorem sB_base4_eq (W : BitVec 64) (c a : Nat) :
    W + BitVec.ofNat 64 c + nb a * 4#64 = at' W (c + 4 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [at', BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- NMAP's base: the parse's room past the arena's base. -/
theorem sB_nmap_eq (W : BitVec 64) (l : Nat) :
    W + 10267656192#64 + nb l * 4#64 = at' W (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * l) := by
  rw [show W_ARENA_SM = 10267656192 from rfl, show 2 ^ EL_UNIT_SHIFT = 4 from rfl, sB_base4_eq]

/-- The next area's base: `4 I` bytes further. -/
theorem sB_next_eq (W : BitVec 64) (c d I : Nat) (h : c + 4 * I = d) :
    at' W c + nb I * 4#64 = at' W d := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [at', nb, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem run_sB {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (x : ConLecheX86.Prove.F0.Layout.Args) (F : SepProp) (g : BitVec 32) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl)) (hax : s.regs.rax.toBitVec = nb x.L)
    (hL1 : W_SMALL_MIN ≤ x.L) (hL2 : x.L < 2 ^ 64)
    (hB : WrOK (at' x.W W_ARENA_SM + BitVec.ofNat 64 OFF_B1) 4)
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 0 10 x.W x.inl x.L) ∗
      (u32At (at' x.W W_ARENA_SM) OFF_B1 0#32 ∗ F)).Satisfies) :
    wpS (sB ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 0 10 x.old) ∗
      (u32At (at' x.W W_ARENA_SM) OFF_B1 g ∗ F)).Satisfies := by
  simp only [sB, List.cons_append, List.nil_append]
  rw [olS_sB]; simp only [cellsAt, u32At]
  simp only [at', W_ARENA_SM, OFF_B1] at hB ⊢
  rw [← h10] at hB ⊢
  xstep 13
  have e4 : s.regs.r10.toBitVec + 10267656196#64 = s.regs.r10.toBitVec + 10267656192#64 + 4#64 := by
    rw [BitVec.add_assoc]; rfl
  try rw [e4] at hB
  rw [e4]
  generalize hr9 : s.regs.r10.toBitVec + 10267656192#64 = B9 at hB ⊢
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  rw [hax] at hv hm
  rw [sB_arena_eq hL1 hL2, sB_idmap_eq, sB_room_eq, sB_top_eq, sB_limit_eq hL1] at hv
  rw [sB_arena_eq hL1 hL2, sB_idmap_eq, ← hv, sB_app_eq hL1, ← hr9, h10, sB_nmap_eq,
    sB_next_eq x.W _ (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit x.L + 4 * smIdmap x.L) (smIdmap x.L) rfl,
    sB_next_eq x.W _ (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit x.L + 8 * smIdmap x.L) (smIdmap x.L) (by omega),
    sB_next_eq x.W _ (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit x.L + 12 * smIdmap x.L) (smIdmap x.L) (by omega)] at hm
  rw [show x.W + 10267656192#64 = at' x.W W_ARENA_SM from rfl] at hm
  rw [slS_sB]
  simp only [cellsAt, u32At, S_ARENA_END, S_ARENA_B, S_IDMAP_CAP, S_HOISTIX_BYTES, S_ARENA_LIMIT,
    ConLecheX86.F2.Prove.F0.LayoutJoinM.S_ARENA_LIMIT_APP, S_NMAP_BASE, S_LMAP_BASE, S_EMAP_BASE, S_HOISTIX_BASE, OFF_B1, C_HOISTIX_SM,
    show nb 268435456 = 268435456#64 from rfl]
  xsep hm

end ConLecheX86.F2.Prove.F0.LayoutJoin
