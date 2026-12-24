import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppH

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat (entry_n)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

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
def ArF (chk : Bool) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (P : List UInt8) (a : Nat) (s : MachineData) : Prop :=
  Ln LG room dc x t j p q g P s ∧ ArgOK P a ∧ a < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧
    s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length) ∧
    s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 14) ∧
    (chk = true → Win (bytesU x.L) (off x.ls j + P.length) kApp1)

inductive AFCut where
  | fn (P : List UInt8) (a : Nat)
  | fnread (P : List UInt8) (a : Nat)
  | fnnum (P : List UInt8) (a : Nat)
  | frdv (P : List UInt8) (a : Nat)

/-- The cut table of the function's field. -/
def afcuts (chk : Bool) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    Cuts AFCut where
  lab
    | .fn .. => "ps_plain__fn"
    | .fnread .. => "ps_plain__fnread"
    | .fnnum .. => "ps_plain__fnnum"
    | .frdv .. => "ps_plain__fn_rd_val"
  pre
    | .fn P a => ArF chk LG room dc x t j p q g P a
    | .fnread P a => fun s => ArF chk LG room dc x t j p q g P a s ∧ s.regs.rax.toBitVec = win x.L (off x.ls j + P.length)
    | .fnnum P a => fun s => Ln LG room dc x t j p q g (P ++ kApp1) s ∧ ArgOK P a ∧ a < p.exprs.size ∧
        s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length)
    | .frdv P a => fun s => Ln LG room dc x t j p q g (P ++ kApp1) s ∧ ArgOK P a ∧ a < p.exprs.size ∧
        s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧
        NumRes (fldA x j (P ++ kApp1).length) s.regs.rax.toBitVec s.regs.rdx.toBitVec
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .fn .. => fun _ => 7
    | .fnread .. => fun _ => 6
    | .fnnum .. => fun _ => 5
    | .frdv .. => fun _ => 4

theorem ArF.same {chk : Bool} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {P : List UInt8} {a : Nat} {s s' : MachineData}
    (h : ArF chk LG room dc x t j p q g P a s) (hL : Ln LG room dc x t j p q g P s') (h1 : s'.regs.rsi = s.regs.rsi)
    (h2 : s'.regs.rdx = s.regs.rdx) (h3 : s'.regs.rdi = s.regs.rdi) : ArF chk LG room dc x t j p q g P a s' :=
  ⟨hL, h.2.1, h.2.2.1, by rw [h1]; exact h.2.2.2.1, by rw [h2]; exact h.2.2.2.2.1, by rw [h3]; exact h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

set_option maxHeartbeats 4000000 in
theorem af_fn {k : Nat} (hk : XInfixAt code k) (chk : Bool) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hie : IeH LG room dc x R ra t j p q T) (P : List UInt8) (a : Nat) :
    (afcuts chk LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.fn P a) := by
  xenter hk
  have hA0 : ArF chk LG room dc x t j p q g P a s := hpre
  obtain ⟨hF, hA, ha, hsi, hdx, hdi, hchk⟩ := hpre
  have h11 := hF.regs.2.2.1
  obtain ⟨hsp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstk, -, -⟩ := hF.regs.1
  obtain ⟨n, d1, d2, hn3, hn9, hoff, hiev, hfn, hsound⟩ := hF.regs.2.2.2.sound
  have h10 := hF.r10
  have hrm := hF.inb (c := 64) (by omega)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W64 (win x.L (off x.ls j + P.length)) :=
    hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hdx
  have k0 := hF.rdok 0 8 (by decide) hdx
  have hS6 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 6#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + (n - 2)) := by
    rw [h10, hoff, sext_off hn3 hn9, hdx]
    have e1 : ∀ y : BitVec 64, y + (BitVec.ofNat 64 n - 8#64) + 6#64 = y + (BitVec.ofNat 64 n - 2#64) := by
      intro y; generalize BitVec.ofNat 64 n = N; bv_omega
    have e2 : BitVec.ofNat 64 n - 2#64 = BitVec.ofNat 64 (n - 2) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e1, e2, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have r1 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec (n - 2) .W64 (by simp only [Width.bytes]; omega) hS6
  have k1 := hF.rdok (n - 2) 8 (by omega) hS6
  simp only [LoopMem] at r0 r1 ⊢
  xrun hk stops ["ps_plain__app_ie"]
  · xcut (.fnread P a)
    · exact ⟨hA0.same hF.same rfl rfl rfl, rfl⟩
    · simp only [LoopMem]; exact hm
  all_goals
    rename_i hw _
    have hw' : win x.L (off x.ls j + P.length) = fnW d1 d2 := by
      exact hw.trans hfn
    have hK : Win (bytesU x.L) (off x.ls j + P.length) kApp1 := (kApp1_of (by omega) (d1 := d1) (d2 := d2)).1 (by rw [hw', BitVec.xor_self]; rfl)
    have hF1 := hF.app hK (by decide)
  ·
    xcut (.fnnum P a)
    · exact ⟨hF1.same, hA, ha, hsi, hdx⟩
    · simp only [LoopMem]; exact hm
  ·
    rename_i hw12
    have hPl : (P ++ kApp1).length = P.length + 6 := by rw [List.length_append]; rfl
    have ho : off x.ls j + (P ++ kApp1).length = off x.ls j + P.length + 6 := by rw [hPl]; omega
    have hcol : x.L[off x.ls j + P.length + 6 - 1]'(by omega) = 0x3A#8 := win_byte (i := 5) hK (by decide) (by omega)
    have hd1 := fn_d1 (L := x.L) (o := off x.ls j + P.length) (by omega) hw'
    have hhit := (hsound x.L (off x.ls j + P.length + 6) (by omega) (by omega) hcol hd1).2 (by
      rw [show off x.ls j + P.length + 6 + n - 8 = off x.ls j + P.length + (n - 2) by omega]; exact hw12)
    have hN := hhit.2.numAtPlain
    have hne : s.regs.r12.toBitVec ≠ 0#64 := by
      have h := hN.win_ne (by omega) (by omega)
      rw [show off x.ls j + P.length + 6 + n - 8 = off x.ls j + P.length + (n - 2) by omega] at h
      intro e; exact h (hw12.trans e)
    obtain ⟨hpos, he11⟩ := h11 hne
    obtain ⟨sF, hl, hT, hF2⟩ := hF1.num (n := n) (v := p.exprs.size - 1) (by rw [ho]; exact hN) (by omega)
    obtain ⟨sA, rfl, hsA⟩ := hA
    refine exit_end fun m hm => hie g _ a (p.exprs.size - 1) _ hF2.same ⟨sA, sF, rfl, hsA, hT⟩ ha (by omega) hsi ?_ ?_
      (by simp only [LoopMem]; exact hm)
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec) = _
      rw [he11]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
    · show s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 14#64 = _
      rw [show (14#64) = 6#64 + 8#64 from rfl, ← BitVec.add_assoc, hS6, BitVec.add_assoc,
        show (8#64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]
      congr 2; rw [List.length_append (bs := sF), hPl, hl]; omega

set_option maxHeartbeats 4000000 in
theorem af_fnread {k : Nat} (hk : XInfixAt code k) (chk : Bool) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hredo : chk = false → RedoH LG room dc x R ra t j p q T) (P : List UInt8) (a : Nat) :
    (afcuts chk LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.fnread P a) := by
  xenter hk
  obtain ⟨hA0, hrax⟩ := hpre
  have hA1 := hA0
  obtain ⟨hF, hA, ha, hsi, hdx, hdi, hchk⟩ := hA1
  obtain ⟨hsp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstk, -, -⟩ := hF.regs.1
  obtain ⟨n, d1, d2, -, -, -, -, hfn, -⟩ := hF.regs.2.2.2.sound
  have hrm := hF.inb (c := 64) (by omega)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hiff := kApp1_of (L := x.L) (o := off x.ls j + P.length) (by omega) (d1 := d1) (d2 := d2)
  rw [← hrax, ← hfn] at hiff
  simp only [LoopMem]
  xrun hk stops ["ps_plain__arg_redo"]
  · rename_i hz
    have hnk : ¬ Win (bytesU x.L) (off x.ls j + P.length) kApp1 := fun h => by
      rw [hiff.2 h] at hz; exact absurd hz (by decide)
    have hc : chk = false := by
      cases hh : chk
      · rfl
      · exact absurd (hchk hh) hnk
    exact exit_end fun m hm => hredo hc g P a _ hF.same hA hdi (by simp only [LoopMem]; exact hm)
  · rename_i hz
    xcut (.fnnum P a)
    · exact ⟨(hF.app (hiff.1 hz) (by decide)).same, hA, ha, hsi, hdx⟩
    · simp only [LoopMem]; exact hm

set_option maxHeartbeats 4000000 in
theorem af_fnnum {k : Nat} (hk : XInfixAt code k) (chk : Bool) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (P : List UInt8) (a : Nat) :
    (afcuts chk LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.fnnum P a) := by
  obtain ⟨k', hk'⟩ := fn_rd_at hk
  xenter hk
  obtain ⟨hF, hA, ha, hsi, hdx⟩ := hpre
  have hPl : (P ++ kApp1).length = P.length + 6 := by rw [List.length_append]; rfl
  have H : ReadH (.of "fn_rd") (fldA x j (P ++ kApp1).length) (fun s' => Ln LG room dc x t j p q g (P ++ kApp1) s' ∧
      s'.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64) (LoopMem dc x R ra t q g)
      ((afcuts chk LG room dc x R ra t j p q g).Tgt (fun st => Runs st.pc st.data T) 5) :=
    { fr := fun s1 s2 ⟨a1, a2⟩ hf => by
        have hf' := hf
        obtain ⟨-, -, -, f4, -⟩ := hf'
        exact ⟨a1.fr hf, by rw [f4]; exact a2⟩
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := afcuts chk LG room dc x R ra t j p q g) (.frdv P a) rfl ⟨h.1, hA, ha, h.2, hN⟩ hm (show 4 < 5 by decide)
      gen := fun s h hm => Runs.done (Or.inl (hgen g s h.1.regs hm)) }
  have hC := read_runs (.of "fn_rd") (rBrace (.of "fn_rd")) hk' _ _ _ H (rr_eight_brace _ hk' _ _ _ H)
  have hdi : s.regs.rdx.toBitVec + 6#64 = (fldA x j (P ++ kApp1).length).p := by
    show s.regs.rdx.toBitVec + BitVec.ofNat 64 6 = x.base + BitVec.ofNat 64 (off x.ls j + _)
    rw [hdx, hPl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rfl
  xstep 2
  refine read_head (rest := []) (.of "fn_rd") _ H hC ⟨hF.same, hsi⟩ hdi hF.fld.1 hF.fld.2 ?_
  intro s' hf hB hN
  xrun hk stops ["ps_plain__gen"]
  xcut (.frdv P a)
  · exact ⟨hB.1.same, hA, ha, hB.2, hN⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm

set_option maxHeartbeats 4000000 in
theorem af_frdv {k : Nat} (hk : XInfixAt code k) (chk : Bool) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hie : IeH LG room dc x R ra t j p q T) (P : List UInt8) (a : Nat) :
    (afcuts chk LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.frdv P a) := by
  xenter hk
  obtain ⟨hF, hA, ha, hsi, n, v, hdx, hax, hv, hnl, hN⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := hF.regs.1
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hS := hsa.state
  have hEx := hacc.2.2.1.2.2.1
  clear hsa hacc
  have hids : (toW q).ids = q.ids := rfl
  simp only [LoopMem, PCells, IdCells, hids, hsz]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__gen", "ps_plain__app_ie"]
  · exact exit_end fun m hm => hgen g _ (hF.same).regs
      (by simp only [LoopMem, PCells, IdCells, hids, hsz]; rw [← h14, ← h15]; exact hm)
  · rename_i hlt
    have hv' : v < p.exprs.size := by
      simp only [hax, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      have h1 : v < 10000000000000000000 := hv
      omega
    have hrt : s.regs.rax.toBitVec.toNat = v := by rw [hax, BitVec.toNat_ofNat]; omega
    obtain ⟨sF, hl, hT, hF2⟩ := hF.num (n := n) (v := v) hN (hN.le19 hv)
    obtain ⟨sA, rfl, hsA⟩ := hA
    xrun hk stops ["ps_plain__gen", "ps_plain__app_ie"]
    refine exit_end fun m hm => hie g _ a v _ hF2.same ⟨sA, sF, rfl, hsA, hT⟩ ha hv' hsi ?_ ?_
      (by simp only [LoopMem, PCells, IdCells, hids, hsz]; rw [← h14, ← h15]; exact hm)
    · show BitVec.setWidth 64 (q.ids.ex.cells.getD (BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4) 0#32) = _
      rw [show BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4 = v by
        rw [BitVec.toNat_mul, hrt, BitVec.toNat_ofNat]; omega]
    · show s.regs.rdx.toBitVec = _
      rw [hdx]; simp only [fldA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2; rw [List.length_append (bs := sF), hl]; omega

/-- **The function's field**, whatever is known of the bytes behind the argument. -/
theorem fnChk_runs {k : Nat} (hk : XInfixAt code k) (chk : Bool) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hie : IeH LG room dc x R ra t j p q T)
    (hredo : chk = false → RedoH LG room dc x R ra t j p q T) : FnH LG room dc x R ra t j p q T chk := by
  intro g P a s hF hA ha hsi hdx hdi hchk hm
  have hR : ∀ i, (afcuts chk LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
    | .fn P a => af_fn hk chk LG room dc x R ra t j p q g hie P a
    | .fnread P a => af_fnread hk chk LG room dc x R ra t j p q g hredo P a
    | .fnnum P a => af_fnnum hk chk LG room dc x R ra t j p q g hgen P a
    | .frdv P a => af_frdv hk chk LG room dc x R ra t j p q g hgen hie P a
  exact runs_trans ((afcuts chk LG room dc x R ra t j p q g).runs_label hR (.fn P a) rfl ⟨hF, hA, ha, hsi, hdx, hdi, hchk⟩ hm) fun _ h => h

/-- **The function's field behind an argument by its image or by the table.** -/
theorem fn_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hie : IeH LG room dc x R ra t j p q T)
    (hredo : RedoH LG room dc x R ra t j p q T) : FnH LG room dc x R ra t j p q T false :=
  fnChk_runs hk false LG room dc x R ra t j p q hgen hie fun _ => hredo

/-- **The function's field behind an argument read by its digits**: `,"fn":` was seen, so there is no way back. -/
theorem fn_runs_k {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hie : IeH LG room dc x R ra t j p q T) :
    FnH LG room dc x R ra t j p q T true :=
  fnChk_runs hk true LG room dc x R ra t j p q hgen hie fun h => Bool.noConfusion h

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
