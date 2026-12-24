import ConLecheX86.F2.Prove.Lvl.FlatNum

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat

namespace ConLecheX86.F2.Prove.Lvl.Flat

/-! ## The end's words -/

theorem arr_at {sp c : BitVec 64} {i q : Nat} (h : c.toNat = i) (hi : i < 8) (hq : q ≤ 328) :
    sp + c * 8#64 + BitVec.ofNat 64 q = sp + BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * i) ∧ (sp + c * 8#64 + BitVec.ofNat 64 q - sp).toNat = q + 8 * i := by
  constructor
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h]; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h]; omega

theorem wor_step (E : List (BitVec 64)) {m k : Nat} (h : k < m) : wor E m (m - k) = wor E m (m - (k + 1)) ||| E.getD k 0#64 := by
  have e : m - k = (m - (k + 1)) + 1 := by omega
  rw [e, wor, show m - (m - (k + 1) + 1) = k by omega]

theorem dif_step (A B : List (BitVec 64)) {m k : Nat} (h : k < m) : dif A B m (m - k) = dif A B m (m - (k + 1)) ||| (wor A m (m - k) &&& ~~~ wor B m (m - k)) := by
  have e : m - k = (m - (k + 1)) + 1 := by omega
  rw [e, dif]

theorem andnot (a b : BitVec 64) : (a ||| b) ^^^ b = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem andnot' (a b : BitVec 64) : (a ||| b) ^^^ a = b &&& ~~~a := by rw [BitVec.or_comm, andnot]

/-- A side has a leaf. -/
theorem walk_ne {l : Level} {P P' : List Name} {L : List (Option Name × Nat)} (h : walk [(l, 0)] 600 [] P = some (L, P')) : L ≠ [] := by
  obtain ⟨⟨Q, hQ, hp⟩, -⟩ := walk_side h
  obtain ⟨-, p, hm, -⟩ := eval_leaves (fun _ => 0) hQ
  intro e
  have := (hp p).2 hm
  rw [e] at this; cases this

theorem ite_eq_bool {p : Prop} {_ : Decidable p} {b : Bool} (n : Nat) (h : p ↔ b = true) : (if p then n else 0) = n * b.toNat := by
  cases b
  · rw [ite_eq_right (fun hp => absurd (h.1 hp) (by decide))]; rfl
  · rw [ite_eq_left (h.2 rfl)]; exact (Nat.mul_one n).symm

/-- **The answer from the end's words.** -/
theorem end_code [XHost] {x : Args} {t : MachineData} {o : G} {m k : Nat} {s : MachineData} (h : KOK x t o m k s) {b1 b2 : Bool}
    (h1 : (dif o.A o.B m m = 0#64 ∧ o.cl.toNat ≤ o.c) ↔ b1 = true) (h2 : (dif o.B o.A m m = 0#64 ∧ o.c ≤ o.cl.toNat) ↔ b2 = true) :
    flatCode x.l x.m = 4 + 1 * b1.toNat + 2 * b2.toNat := by
  have nL := walk_ne h.runL
  have nN := walk_ne h.runR
  have e1 : (ConstLe o.Nl o.N ∧ ParamLe o.Nl o.N) ↔ b1 = true := by
    rw [← h1, dif_zero h.tab h.eA h.eB h.m8 h.loL h.loN, h.cL.constLe h.cN nN, and_comm]
  have e2 : (ConstLe o.N o.Nl ∧ ParamLe o.N o.Nl) ↔ b2 = true := by
    rw [← h2, dif_zero h.tab h.eB h.eA h.m8 h.loN h.loL, h.cN.constLe h.cL nL, and_comm]
  rw [flatCode_some h.runL h.runR, ite_eq_bool 1 e1, ite_eq_bool 2 e2]

/-- A test of two numbers, taken. -/
theorem ult_yes {a b : BitVec 64} {u v : Nat} (ha : a.toNat = u) (hb : b.toNat = v) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) (h : (BitVec.setWidth 32 a).ult (BitVec.setWidth 32 b) = true) : ¬ v ≤ u := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, ha, hb, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h; omega

theorem ult_no {a b : BitVec 64} {u v : Nat} (ha : a.toNat = u) (hb : b.toNat = v) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) (h : (BitVec.setWidth 32 a).ult (BitVec.setWidth 32 b) = false) : v ≤ u := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth, ha, hb, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h; omega

theorem bit_diff {w : BitVec 64} {p : Prop} (h : (w == 0#64) = false) : (w = 0#64 ∧ p) ↔ false = true :=
  ⟨fun ⟨e, _⟩ => by rw [e] at h; exact absurd h (by decide), fun h => absurd h (by decide)⟩

theorem bit_more {w : BitVec 64} {p : Prop} (h : ¬ p) : (w = 0#64 ∧ p) ↔ false = true := ⟨fun ⟨_, e⟩ => absurd e h, fun h => absurd h (by decide)⟩

theorem bit_yes {w : BitVec 64} {p : Prop} (h : w = 0#64) (hp : p) : (w = 0#64 ∧ p) ↔ true = true := ⟨fun _ => rfl, fun _ => ⟨h, hp⟩⟩

variable [XHost]

section
variable {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hE : Env x t)
include hk hE

set_option maxHeartbeats 4000000 in
/-- A round of the end's loop; behind the last one the answer. -/
theorem r_k (o : G) (q i : Nat) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.k o q i) := by
  xenter hk
  have hW := hE.wr
  have hsp := hpre.sp
  have hAl := hpre.eA.len
  have hAl2 := hpre.tab.len
  have hBl := hpre.eB.len
  have hi8 : i < 8 := Nat.lt_of_lt_of_le hpre.km hpre.m8
  rw [← hsp] at hW
  obtain ⟨a1, a2⟩ := arr_at (sp := s.regs.rsp.toBitVec) (q := 264) hpre.rsi hi8 (by decide)
  obtain ⟨b1, b2⟩ := arr_at (sp := s.regs.rsp.toBitVec) (q := 328) hpre.rsi hi8 (by decide)
  have r1 : RdOK (s.regs.rsp.toBitVec + s.regs.rsi.toBitVec * 8#64 + 264#64) 8 := RdOK.of_wr (hW.within (by rw [a2]; omega))
  have r2 : RdOK (s.regs.rsp.toBitVec + s.regs.rsi.toBitVec * 8#64 + 328#64) 8 := RdOK.of_wr (hW.within (by rw [b2]; omega))
  have hA8 : i < o.A.length := by omega
  have hB8 : i < o.B.length := by omega
  simp only [Mem]
  rw [← hsp]
  rw [cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
  have KK := fun (_ : Unit) => And.intro a1 b1
  clear a1 a2 b1 b2
  have n9 : s.regs.r9.toBitVec ||| o.A.getD i 0#64 = wor o.A q (q - i) := by rw [wor_step _ hpre.km, hpre.r9]
  have n10 : s.regs.r10.toBitVec ||| o.B.getD i 0#64 = wor o.B q (q - i) := by rw [wor_step _ hpre.km, hpre.r10]
  have n11 : s.regs.r11.toBitVec ||| (s.regs.r9.toBitVec ||| o.A.getD i 0#64 ||| (s.regs.r10.toBitVec ||| o.B.getD i 0#64)) ^^^ (s.regs.r10.toBitVec ||| o.B.getD i 0#64) = dif o.A o.B q (q - i) := by
    rw [n9, n10, andnot, dif_step _ _ hpre.km, hpre.r11]
  have n12 : s.regs.r12.toBitVec ||| (s.regs.r9.toBitVec ||| o.A.getD i 0#64 ||| (s.regs.r10.toBitVec ||| o.B.getD i 0#64)) ^^^ (s.regs.r9.toBitVec ||| o.A.getD i 0#64) = dif o.B o.A q (q - i) := by
    rw [n9, n10, andnot', dif_step _ _ hpre.km, hpre.r12]
  have cl32 := o.cl.isLt
  have c32 : o.c < 2 ^ 32 := Nat.lt_of_le_of_lt hpre.cb (by decide)
  have hrcx := hpre.rcx
  have hrbx := hpre.rbx
  have N := fun (_ : Unit) => And.intro n9 (And.intro n10 (And.intro n11 n12))
  clear n9 n10 n11 n12
  xrun hk
  all_goals obtain ⟨n9, n10, n11, n12⟩ := N ()
  ·
    rename_i h0
    obtain ⟨a1, b1⟩ := KK ()
    obtain ⟨i', rfl⟩ := step_some hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) h0
    xcut (.k o q i')
    · exact { hpre with rsi := step_word hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) rfl, km := Nat.lt_of_succ_lt hpre.km, r9 := n9, r10 := n10, r11 := n11, r12 := n12 }
    · simp only [Mem]
      rw [← hsp, cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
      xsep hm
    · show 100 + i' < 100 + (i' + 1); omega
  · rename_i h0 _ h1 _ h2
    obtain ⟨a1, b1⟩ := KK ()
    obtain rfl := step_none hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) h0
    rw [n11, Nat.sub_zero] at h1
    rw [n12, Nat.sub_zero] at h2
    xcut (.out o)
    · refine ⟨hsp, hpre.r15, hpre.r14, hpre.df, hpre.kept, ?_, hAl2, hAl, hBl, hpre.wsl⟩
      rw [end_code hpre (b1 := false) (b2 := false) (bit_diff h1) (bit_diff h2)]; rfl
    · simp only [Mem]
      rw [← hsp, cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
      xsep hm
  · rename_i h0 _ h1 _ h2 h3
    obtain ⟨a1, b1⟩ := KK ()
    obtain rfl := step_none hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) h0
    rw [n11, Nat.sub_zero] at h1
    rw [n12, Nat.sub_zero] at h2
    xcut (.out o)
    · refine ⟨hsp, hpre.r15, hpre.r14, hpre.df, hpre.kept, ?_, hAl2, hAl, hBl, hpre.wsl⟩
      rw [end_code hpre (b1 := false) (b2 := false) (bit_diff h1) (bit_more (ult_yes hrcx hrbx cl32 c32 h3))]; rfl
    · simp only [Mem]
      rw [← hsp, cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
      xsep hm
  · rename_i h0 _ h1 _ h2 h3 _
    obtain ⟨a1, b1⟩ := KK ()
    obtain rfl := step_none hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) h0
    rw [n11, Nat.sub_zero] at h1
    rw [n12, Nat.sub_zero] at h2
    xcut (.out o)
    · refine ⟨hsp, hpre.r15, hpre.r14, hpre.df, hpre.kept, ?_, hAl2, hAl, hBl, hpre.wsl⟩
      rw [end_code hpre (b1 := false) (b2 := true) (bit_diff h1) (bit_yes h2 (ult_no hrcx hrbx cl32 c32 h3))]; rfl
    · simp only [Mem]
      rw [← hsp, cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
      xsep hm
  · rename_i h0 _ h1 hc _ h2
    obtain ⟨a1, b1⟩ := KK ()
    obtain rfl := step_none hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) h0
    rw [n11, Nat.sub_zero] at h1
    rw [n12, Nat.sub_zero] at h2
    xcut (.out o)
    · refine ⟨hsp, hpre.r15, hpre.r14, hpre.df, hpre.kept, ?_, hAl2, hAl, hBl, hpre.wsl⟩
      rw [end_code hpre (b1 := false) (b2 := false) (bit_more (ult_yes hrbx hrcx c32 cl32 hc)) (bit_diff h2)]; rfl
    · simp only [Mem]
      rw [← hsp, cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
      xsep hm
  · rename_i h0 _ h1 hc _ h2 h3
    obtain ⟨a1, b1⟩ := KK ()
    obtain rfl := step_none hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) h0
    rw [n11, Nat.sub_zero] at h1
    rw [n12, Nat.sub_zero] at h2
    xcut (.out o)
    · refine ⟨hsp, hpre.r15, hpre.r14, hpre.df, hpre.kept, ?_, hAl2, hAl, hBl, hpre.wsl⟩
      rw [end_code hpre (b1 := false) (b2 := false) (bit_more (ult_yes hrbx hrcx c32 cl32 hc)) (bit_more (ult_yes hrcx hrbx cl32 c32 h3))]; rfl
    · simp only [Mem]
      rw [← hsp, cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
      xsep hm
  · rename_i h0 _ h1 hc _ h2 h3 _
    obtain ⟨a1, b1⟩ := KK ()
    obtain rfl := step_none hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) h0
    rw [n11, Nat.sub_zero] at h1
    rw [n12, Nat.sub_zero] at h2
    xcut (.out o)
    · refine ⟨hsp, hpre.r15, hpre.r14, hpre.df, hpre.kept, ?_, hAl2, hAl, hBl, hpre.wsl⟩
      rw [end_code hpre (b1 := false) (b2 := true) (bit_more (ult_yes hrbx hrcx c32 cl32 hc)) (bit_yes h2 (ult_no hrcx hrbx cl32 c32 h3))]; rfl
    · simp only [Mem]
      rw [← hsp, cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
      xsep hm
  · rename_i h0 _ h1 hc _ h2
    obtain ⟨a1, b1⟩ := KK ()
    obtain rfl := step_none hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) h0
    rw [n11, Nat.sub_zero] at h1
    rw [n12, Nat.sub_zero] at h2
    xcut (.out o)
    · refine ⟨hsp, hpre.r15, hpre.r14, hpre.df, hpre.kept, ?_, hAl2, hAl, hBl, hpre.wsl⟩
      rw [end_code hpre (b1 := true) (b2 := false) (bit_yes h1 (ult_no hrbx hrcx c32 cl32 hc)) (bit_diff h2)]; rfl
    · simp only [Mem]
      rw [← hsp, cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
      xsep hm
  · rename_i h0 _ h1 hc _ h2 h3
    obtain ⟨a1, b1⟩ := KK ()
    obtain rfl := step_none hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) h0
    rw [n11, Nat.sub_zero] at h1
    rw [n12, Nat.sub_zero] at h2
    xcut (.out o)
    · refine ⟨hsp, hpre.r15, hpre.r14, hpre.df, hpre.kept, ?_, hAl2, hAl, hBl, hpre.wsl⟩
      rw [end_code hpre (b1 := true) (b2 := false) (bit_yes h1 (ult_no hrbx hrcx c32 cl32 hc)) (bit_more (ult_yes hrcx hrbx cl32 c32 h3))]; rfl
    · simp only [Mem]
      rw [← hsp, cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
      xsep hm
  · rename_i h0 _ h1 hc _ h2 h3 _
    obtain ⟨a1, b1⟩ := KK ()
    obtain rfl := step_none hpre.rsi (Nat.le_trans (Nat.le_of_lt hi8) (by decide)) h0
    rw [n11, Nat.sub_zero] at h1
    rw [n12, Nat.sub_zero] at h2
    xcut (.out o)
    · refine ⟨hsp, hpre.r15, hpre.r14, hpre.df, hpre.kept, ?_, hAl2, hAl, hBl, hpre.wsl⟩
      rw [end_code hpre (b1 := true) (b2 := true) (bit_yes h1 (ult_no hrbx hrcx c32 cl32 hc)) (bit_yes h2 (ult_no hrcx hrbx cl32 c32 h3))]; rfl
    · simp only [Mem]
      rw [← hsp, cell64 (a := s.regs.rsp.toBitVec + 264#64) hA8 a1, cell64 (a := s.regs.rsp.toBitVec + 328#64) hB8 b1]
      xsep hm

end

end ConLecheX86.F2.Prove.Lvl.Flat
