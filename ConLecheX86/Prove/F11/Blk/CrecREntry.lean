import ConLecheX86.Prove.F11.Blk.CrecCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.Store (pack fld)
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)
open ConLecheX86.Prove.Env.Halves (halves join32)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.CrecMakeCode

namespace ConLecheX86.Prove.F11.Blk.CrecAny

namespace REntry

/-! ## ENV's cells as the entry reads them -/

/-- ENV's cells the entry does not read (one factor for the stepper). -/
def entRest (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

/-- ENV's cells with the five state words the entry reads apart. -/
def entCells (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗ ((S + 1392#64) ↦₆₄ e.rb) ∗ entRest S e

theorem envCells_ent (S : BitVec 64) (e : EnvImg) : EnvCells S e = entCells S e := by
  simp only [EnvCells, entCells, entRest]; ac_rfl

/-! ## Facts of the branches -/

theorem kb_eq {v : BitVec 64} {c : Nat} (hc : c < 256) (h : BitVec.setWidth 8 v = BitVec.ofNat 8 c) :
    v.toNat % 256 = c := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this
  exact this

theorem kb_ne {v : BitVec 64} {c : Nat} (hc : c < 256) (h : (BitVec.setWidth 8 v == BitVec.ofNat 8 c) = false) :
    v.toNat % 256 ≠ c := by
  intro he
  rw [beq_eq_false_iff_ne] at h
  apply h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  exact he

theorem hasFire_of {x : CmE} (h : (dwW x 6 == 0#64) = false) : hasFire x = true := by
  simp only [hasFire, bne, h, Bool.not_false]

theorem hasFire_not {x : CmE} (h : dwW x 6 = 0#64) : hasFire x = false := by
  simp only [hasFire, bne, h, beq_self_eq_true, Bool.not_true]

theorem ar_of_z {ar : Bool} {t s : MachineData} (harea : AreaArg ar t.noMem) (hdi : s.regs.rdi = t.regs.rdi)
    (h : BitVec.setWidth 32 s.regs.rdi.toBitVec = 0#32) : ar = false := by
  cases ar
  · rfl
  · exfalso
    refine harea ?_
    show (BitVec.setWidth 32 t.regs.rdi.toBitVec).toNat = 0
    rw [← hdi, h]; rfl

theorem ar_of_nz {ar : Bool} {t s : MachineData} (harea : AreaArg ar t.noMem) (hdi : s.regs.rdi = t.regs.rdi)
    (h : (BitVec.setWidth 32 s.regs.rdi.toBitVec == 0#32) = false) : ar = true := by
  cases ar
  · exfalso
    rw [beq_eq_false_iff_ne] at h
    apply h
    have : (BitVec.setWidth 32 t.regs.rdi.toBitVec).toNat = 0 := harea
    rw [hdi]; exact BitVec.eq_of_toNat_eq this
  · rfl

theorem rcx0 {rt len : Nat} (h1 : rt ≤ len) (h2 : len = cOvlRecW) :
    (201326592#64 - BitVec.ofNat 64 (8 * rt)).toNat = 8 * (len - rt) := by
  unfold cOvlRecW at h2
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem rcx1 {et len : Nat} (h1 : et ≤ len) (h2 : len < 2 ^ 32) :
    (BitVec.ofNat 64 (8 * len) - BitVec.ofNat 64 (8 * et)).toNat = 8 * (len - et) := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## The size the text computes, per path -/

theorem szA_ctor {x : CmE} {ar : Bool} {g : CmG} (n4 : kindB x ≠ 4) (n6 : kindB x ≠ 6) :
    szA x ar g = 6 + lw2 (cntW g.lw) := by
  simp only [szA, szOf, n4, n6, ↓reduceIte, Nat.add_zero]

theorem szA_rec0 {x : CmE} {ar : Bool} {g : CmG} (k6 : kindB x = 6) (nf : hasFire x = false) :
    szA x ar g = 6 + lw2 (cntW g.lw) + 2 * nRul x := by
  simp only [szA, szOf, k6, nf, show ((6:Nat) = 4) = False from by decide, ↓reduceIte, Nat.add_zero,
    Bool.false_eq_true]

theorem szA_rec1 {x : CmE} {ar : Bool} {g : CmG} (k6 : kindB x = 6) (hf : hasFire x = true)
    (n1 : fireKind g ≠ 1) : szA x ar g = 6 + lw2 (cntW g.lw) + (2 * nRul x + (nLev g + 3) / 2) := by
  simp only [szA, szOf, k6, hf, n1, show ((6:Nat) = 4) = False from by decide, ↓reduceIte, Nat.add_zero]

theorem szA_rec2 {x : CmE} {ar : Bool} {g : CmG} (k6 : kindB x = 6) (hf : hasFire x = true)
    (k1 : fireKind g = 1) :
    szA x ar g = 6 + lw2 (cntW g.lw) + (2 * nRul x + ((nLev g + 3) / 2 + lw2 (nPin g))) := by
  simp only [szA, szOf, k6, hf, k1, show ((6:Nat) = 4) = False from by decide, ↓reduceIte]

theorem szA_ind0 {x : CmE} {ar : Bool} {g : CmG} (k4 : kindB x = 4) (nt : hasTab x ar = false) :
    szA x ar g = 6 + lw2 (cntW g.lw) + (lw2 (cntW g.aw) + lw2 (cntW g.cw)) := by
  simp only [szA, szOf, k4, nt, ↓reduceIte, Nat.add_zero, Bool.false_eq_true]

theorem szA_ind1 {x : CmE} {ar : Bool} {g : CmG} (k4 : kindB x = 4) (ht : hasTab x ar = true) :
    szA x ar g = 6 + lw2 (cntW g.lw) + (lw2 (cntW g.aw) + lw2 (cntW g.cw) + (nFld g + 5) / 2) := by
  simp only [szA, szOf, k4, ht, ↓reduceIte]

theorem pin_addr (F : BitVec 64) (v : BitVec 32) :
    F + ((BitVec.setWidth 64 v + 3#64) >>> 1) * 8#64 = F + BitVec.ofNat 64 (4 * (2 + rnd2 v.toNat)) := by
  have hv := v.isLt
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, rnd2]
  omega

/-- The toNat of the size words the text computes (32-bit counts, no wrap). -/
macro "rent_bvsz" : tactic => `(tactic| (
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, cntW, nRul, nLev, nFld, nPin, lw2, rnd2]
  omega))

/-- A factor kept apart from the stepper (the identity). -/
def hid (P : SepProp) : SepProp := P

theorem take6 (ws : List (BitVec 64)) (o : Nat) (h : o + 6 ≤ ws.length) :
    (ws.drop o).take 6 = [ws.getD o 0#64, ws.getD (o + 1) 0#64, ws.getD (o + 2) 0#64, ws.getD (o + 3) 0#64,
      ws.getD (o + 4) 0#64, ws.getD (o + 5) 0#64] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega
  · intro i h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    simp only [List.getElem_take, List.getElem_drop]
    rcases i with _ | _ | _ | _ | _ | _ | i
    all_goals first
      | (exfalso; omega)
      | simp (disch := omega) [List.getD_eq_getElem?_getD]

theorem hdr_cells (a : BitVec 64) (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    (a ↦₆₄* [w0, w1, w2, w3, w4, w5]) = (a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗
      ((a + 24#64) ↦₆₄ w3) ∗ ((a + 32#64) ↦₆₄ w4) ∗ ((a + 40#64) ↦₆₄ w5) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc]
  rfl

open X86WP.Heap.SepProp in
theorem testM_fit (x : CmE) (ar : Bool) (hfit : oA x ar + 6 ≤ (wsA x ar).length) :
    testM x ar = ((x.S + slotA ar) ↦₆₄ topA x ar) ∗
      hid ((bA x ar ↦₆₄* (wsA x ar).take (oA x ar)) ∗ ((topA x ar + 48#64) ↦₃₂* frA x ar)) ∗
      ((topA x ar ↦₆₄ oldW x ar 0) ∗ ((topA x ar + 8#64) ↦₆₄ oldW x ar 1) ∗ ((topA x ar + 16#64) ↦₆₄ oldW x ar 2) ∗
        ((topA x ar + 24#64) ↦₆₄ oldW x ar 3) ∗ ((topA x ar + 32#64) ↦₆₄ oldW x ar 4) ∗
        ((topA x ar + 40#64) ↦₆₄ oldW x ar 5)) ∗
      EnvRest x.S x.e ar ∗ x.src := by
  have e1 : wsA x ar = (wsA x ar).take (oA x ar) ++ (((wsA x ar).drop (oA x ar)).take 6 ++
      (wsA x ar).drop (oA x ar + 6)) := by
    rw [show (wsA x ar).drop (oA x ar + 6) = ((wsA x ar).drop (oA x ar)).drop 6 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  have hl1 : ((wsA x ar).take (oA x ar)).length = oA x ar := by
    rw [List.length_take]; omega
  have hl2 : (((wsA x ar).drop (oA x ar)).take 6).length = 6 := by
    rw [List.length_take, List.length_drop]; omega
  unfold testM hid
  conv => lhs; rw [e1, WordList.words_append, WordList.words_append, hl1, hl2,
    ConLecheX86.Prove.Env.Halves.words_halves _ ((wsA x ar).drop (oA x ar + 6)), take6 _ _ hfit, hdr_cells]
  simp only [oldW, topA, bA, frA, wsA, oA, Nat.add_zero, sepConj_assoc]
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  ac_rfl

theorem szA_ge (x : CmE) (ar : Bool) (g : CmG) : 6 ≤ szA x ar g := by
  unfold szA szOf; omega

theorem ult_room {c r : BitVec 64} {F sz : Nat} (hc : c.toNat = 8 * F) (hr : r.toNat = sz) :
    (c >>> 3).ult r = decide (F < sz) := by
  have : (c >>> 3).toNat = F := by rw [BitVec.toNat_ushiftRight, hc, Nat.shiftRight_eq_div_pow]; omega
  rw [BitVec.ult_eq_decide, this, hr]

theorem slot_val (a r : BitVec 64) (sz : Nat) (h : r.toNat = sz) (hs : 8 * sz < 2 ^ 64) :
    a + r * 8#64 = a + BitVec.ofNat 64 (8 * sz) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, h, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem c0_val [XHost] (d r : BitVec 64) (sz : Nat) (h : r.toNat = sz) (hs : sz < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 d) ||| r <<< 32) = pack (d.toNat % 2 ^ 32) sz :=
  ConLecheX86.Prove.Env.InstallCv.or_shl_pack' (by rw [h]; exact Nat.mod_eq_of_lt hs)
    (ConLecheX86.Prove.Env.InstallCv.zext32_toNat d) (Nat.mod_lt _ (by decide))

theorem c1_val [XHost] (a b d : BitVec 64) (o : Nat) (ha : a = b + BitVec.ofNat 64 (8 * o)) (ho : o + 6 < 2 ^ 32) :
    ((a + 48#64 - b) >>> 3 <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 d)) = pack (d.toNat % 2 ^ 32) (o + 6) := by
  have e : (a + 48#64 - b) >>> 3 = BitVec.ofNat 64 (o + 6) := by
    subst ha
    apply BitVec.eq_of_toNat_eq
    rw [show b + BitVec.ofNat 64 (8 * o) + 48#64 - b = BitVec.ofNat 64 (8 * o + 48) by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_comm, BitVec.add_sub_cancel]]
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [e]
  exact ConLecheX86.Prove.Env.InstallCv.or_shl_pack (by rw [BitVec.toNat_ofNat]; omega)
    (ConLecheX86.Prove.Env.InstallCv.zext32_toNat d) (Nat.mod_lt _ (by decide)) ho

theorem r8_lps (v : BitVec 32) : (BitVec.setWidth 64 v + 1#64).toNat = v.toNat + 1 := by
  have := v.isLt
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem otop {x : CmE} {ar : Bool} (h : AreaRoomOK x.e ar) : oA x ar ≤ (wsA x ar).length := by
  cases ar
  · exact h.1
  · exact h.1

theorem alen {x : CmE} {ar : Bool} (h : AreaRoomOK x.e ar) : (wsA x ar).length < 2 ^ 32 := by
  cases ar
  · rw [show (wsA x false).length = cOvlRecW from h.2.1]; unfold cOvlRecW; decide
  · exact h.2.1

variable [XHost]

open X86WP.Heap.SepProp in
theorem exit_test {x : CmE} {ar : Bool} {g : CmG} {Rf : SepProp} {ra : Int64} {t s : MachineData}
    {M : DataMem → Prop} {n : Nat}
    (hb : Base t s) (hfx : Fx x ar g t) (hdi : s.regs.rdi = t.regs.rdi) (h14 : s.regs.r14 = t.regs.r14)
    (h11 : s.regs.r11.toBitVec.toNat = szA x ar g) (h10 : s.regs.r10.toBitVec = bA x ar)
    (hax : s.regs.rax.toBitVec = topA x ar) (h8 : s.regs.r8.toBitVec = x.S + slotA ar)
    (hcx : s.regs.rcx.toBitVec.toNat = 8 * ((wsA x ar).length - oA x ar))
    (hM : ∀ m, M m → m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((EnvCells x.S x.e ∗ x.src) ∗ Rf))
    (hn : mu x ar g 0 .test < n) :
    ExitS (fun a s' => Runs a s' ((cuts x ar g Rf ra t).Tgt (Out x ar Rf ra t) n))
      (Kraken.Labels.label! "ib_crec_make__test") s M := by
  refine exit_cut (C := cuts x ar g Rf ra t) .test rfl (fun m hm => ⟨?_, ?_, ?_⟩)
  · exact ⟨hb, hfx, hdi, h14, h11, h10, hax, h8, hcx⟩
  · show frameM Rf ra (testM x ar) _ m
    unfold frameM testM
    rw [BitVec.sub_zero, memRegion_zero, emp_sepConj]
    have := hM m hm
    rw [envCells_split x.S x.e ar] at this
    simpa only [sepConj_assoc] using this
  · exact hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem room_go' {k : Nat} (hk : XInfixAt code k) {x : CmE} {ar : Bool} {g : CmG} {Rf : SepProp} {ra : Int64}
    {t s : MachineData}
    (hb : Base t s) (hfx : Fx x ar g t) (hdi : s.regs.rdi = t.regs.rdi) (h14 : s.regs.r14 = t.regs.r14)
    (h11 : s.regs.r11.toBitVec.toNat = szA x ar g) :
    ExitS (fun a s' => Runs a s' ((cuts x ar g Rf ra t).Tgt (Out x ar Rf ra t) (mu x ar g 0 .entry)))
      (Kraken.Labels.label! "ib_crec_make__room") s
      (Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((entCells s.regs.r14.toBitVec x.e ∗ x.src) ∗ Rf))) := by
  have hfx' := hfx
  obtain ⟨⟨hS, harea, hD, hdesc, hroom, htop⟩, ⟨hwS, henv, hrD, hbacc, hro, hwr⟩, -, -⟩ := hfx'
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hwS
  have hr1392 : RdOK (s.regs.r14.toBitVec + 1392#64) 8 := RdOK.of_wr (hwS'.sub 1392 8 (by omega))
  have hr544 : RdOK (s.regs.r14.toBitVec + 544#64) 8 := RdOK.of_wr (hwS'.sub 544 8 (by omega))
  have hr1248 : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := RdOK.of_wr (hwS'.sub 1248 8 (by omega))
  have hr1256 : RdOK (s.regs.r14.toBitVec + 1256#64) 8 := RdOK.of_wr (hwS'.sub 1256 8 (by omega))
  have hr1264 : RdOK (s.regs.r14.toBitVec + 1264#64) 8 := RdOK.of_wr (hwS'.sub 1264 8 (by omega))
  have hmu : mu x ar g 0 .test < mu x ar g 0 .entry := by simp only [mu, rank]; omega
  simp only [entCells]
  xrun hk
  ·
    have har := ar_of_z harea hdi (by assumption)
    subst har
    refine exit_test hb hfx hdi h14 h11 rfl rfl (by rw [hS']; rfl) ?_ ?_ hmu
    · exact rcx0 hroom.1 hroom.2.1
    · intro m hm
      rw [envCells_ent, ← hS']
      simp only [entCells]
      xsep hm
  ·
    have har := ar_of_nz harea hdi (by assumption)
    subst har
    refine exit_test hb hfx hdi h14 h11 rfl rfl (by rw [hS']; rfl) ?_ ?_ hmu
    · exact rcx1 hroom.1 hroom.2.1
    · intro m hm
      rw [envCells_ent, ← hS']
      simp only [entCells]
      xsep hm

theorem room_go {k : Nat} (hk : XInfixAt code k) {x : CmE} {ar : Bool} {g : CmG} {Rf : SepProp} {ra : Int64}
    {t s : MachineData} {M : DataMem → Prop}
    (hb : Base t s) (hfx : Fx x ar g t) (hdi : s.regs.rdi = t.regs.rdi) (h14 : s.regs.r14 = t.regs.r14)
    (h11 : s.regs.r11.toBitVec.toNat = szA x ar g)
    (hM : ∀ m, M m → m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((entCells s.regs.r14.toBitVec x.e ∗ x.src) ∗ Rf)) :
    ExitS (fun a s' => Runs a s' ((cuts x ar g Rf ra t).Tgt (Out x ar Rf ra t) (mu x ar g 0 .entry)))
      (Kraken.Labels.label! "ib_crec_make__room") s M :=
  fun m hm => room_go' hk hb hfx hdi h14 h11 m (hM m hm)

end REntry

open REntry

variable [XHost]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `entry`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .entry := by
  xenter hk
  obtain ⟨hb, hfx, hdi, h14⟩ := hpre
  have hfx' := hfx
  obtain ⟨⟨hS, harea, hD, hdesc, hroom, htop⟩, ⟨hwS, henv, hrD, hbacc, hro, hwr⟩, hsrc, -⟩ := hfx'
  obtain ⟨hsw, hdl, hswl, hcl, hind, hrec⟩ := hsrc
  have hsi : s.regs.rsi = t.regs.rsi := hb.2.2.2.2.2.2.1
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hD' : s.regs.rsi.toBitVec = x.D := by rw [hsi]; exact hD
  simp only [frameM, crecMakeAC, envCells_ent]
  rw [← hS']
  simp only [entCells]
  have hd2 : RdFrom x.src (s.regs.rsi.toBitVec + 16#64) .W64 (dwW x 2) := by
    rw [hD']; exact (hsw 2 (by omega)).1
  have hd2' := hd2.2
  have hl0 : RdFrom x.src (dwW x 2) .W32 ((halves g.lw).getD 0 0#32) := by
    have := srcWords_u32 hswl (j := 0) (by omega)
    rw [show dwW x 2 = dwW x 2 + BitVec.ofNat 64 (4 * 0) by simp]; exact this
  have hl0' := hl0.2
  have hk8 : RdFrom x.src s.regs.rsi.toBitVec .W8 ((dwW x 0).setWidth 8) := by
    have := (hsw 0 (by omega)).2.2.2
    rw [show x.D + BitVec.ofNat 64 (8 * 0) = x.D by simp] at this
    rw [hD']; exact this
  have hk8' := hk8.2
  have hd5 : RdFrom x.src (s.regs.rsi.toBitVec + 40#64) .W32 ((dwW x 5).setWidth 32) := by
    rw [hD']; exact (hsw 5 (by omega)).2.1
  have hd5' := hd5.2
  have hd5w : RdFrom x.src (s.regs.rsi.toBitVec + 40#64) .W64 (dwW x 5) := by
    rw [hD']; exact (hsw 5 (by omega)).1
  have hd5w' := hd5w.2
  have hd4 : RdFrom x.src (s.regs.rsi.toBitVec + 32#64) .W64 (dwW x 4) := by
    rw [hD']; exact (hsw 4 (by omega)).1
  have hd4' := hd4.2
  have hd6 : RdFrom x.src (s.regs.rsi.toBitVec + 48#64) .W64 (dwW x 6) := by
    rw [hD']; exact (hsw 6 (by omega)).1
  have hd6' := hd6.2
  have bl := ((halves g.lw).getD 0 0#32).isLt
  have b5 := (dwW x 5).isLt
  have hid := fun (_ : Unit) => (⟨hb, hfx, hdi, h14, harea, hind, hrec⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hmem hb hfx hdi h14 hS harea hD hdesc hroom htop hwS henv hrD hbacc hro hwr hsw hdl hswl hcl hind hrec hsi
    hS' hD' bl b5
  xstep 15
  rotate_left
  all_goals (refine match hid () with
    | ⟨hb, hfx, hdi, h14, harea, hind, hrec⟩ => ?_; clear hid)
  ·
    have n4 := kb_ne (v := dwW x 0) (c := 4) (by decide) (by assumption)
    have n6 := kb_ne (v := dwW x 0) (c := 6) (by decide) (by assumption)
    refine room_go hk hb hfx hdi h14 ?_ (fun m hm => by simp only [entCells]; xsep hm)
    dsimp only
    rw [szA_ctor n4 n6]; rent_bvsz
  ·
    have k6 := kb_eq (v := dwW x 0) (c := 6) (by decide) (by assumption)
    have nf := hasFire_not (x := x) (by assumption)
    refine room_go hk hb hfx hdi h14 ?_ (fun m hm => by simp only [entCells]; xsep hm)
    dsimp only
    rw [szA_rec0 k6 nf]; rent_bvsz
  ·
    have hk6 : kindB x = 6 := kb_eq (v := dwW x 0) (c := 6) (by decide) (by assumption)
    have hf : hasFire x = true := hasFire_of (by assumption)
    obtain ⟨-, hfire⟩ := hrec hk6
    obtain ⟨hswf, hnl, hnp⟩ := hfire hf
    have hF1 : RdFrom x.src (dwW x 6 + 4#64) .W32 ((halves g.fw).getD 1 0#32) :=
      srcWords_u32 hswf (j := 1) (by omega)
    have hF1' := hF1.2
    have hF0b : RdFrom x.src (dwW x 6) .W8 ((g.fw.getD 0 0#64).setWidth 8) := by
      have := (hswf 0 (by omega)).2.2.2
      rw [show dwW x 6 + BitVec.ofNat 64 (8 * 0) = dwW x 6 by simp] at this
      exact this
    have hF0b' := hF0b.2
    have bf := ((halves g.fw).getD 1 0#32).isLt
    have hid := fun (_ : Unit) => (⟨hb, hfx, hdi, h14, harea, hind, hk6, hf, hswf, hnp⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _)
    clear hb hfx hdi h14 harea hind hrec hk6 hf hfire hswf hnl hnp bf
    xstep 6
    all_goals (refine match hid () with
      | ⟨hb, hfx, hdi, h14, harea, hind, hk6, hf, hswf, hnp⟩ => ?_; clear hid)
    ·
      have n1 := kb_ne (v := g.fw.getD 0 0#64) (c := 1) (by decide) (by assumption)
      refine room_go hk hb hfx hdi h14 ?_ (fun m hm => by simp only [entCells]; xsep hm)
      dsimp only
      rw [szA_rec1 hk6 hf n1]; rent_bvsz
    ·
      have k1 := kb_eq (v := g.fw.getD 0 0#64) (c := 1) (by decide) (by assumption)
      have hFp : RdFrom x.src (dwW x 6 + ((BitVec.setWidth 64 ((halves g.fw).getD 1 0#32) + 3#64) >>> 1) * 8#64)
          .W32 ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32) := by
        rw [pin_addr]
        exact srcWords_u32 hswf (j := 2 + rnd2 (nLev g)) (by have := hnp k1; omega)
      have hFp' := hFp.2
      have bp := ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32).isLt
      have hid := fun (_ : Unit) => (⟨hb, hfx, hdi, h14, harea, hind, hk6, hf, k1⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _)
      clear hb hfx hdi h14 harea hind hk6 hf hswf hnp k1 bp
      xrun hk stops ["ib_crec_make__room"]
      all_goals (refine match hid () with
        | ⟨hb, hfx, hdi, h14, harea, hind, hk6, hf, k1⟩ => ?_; clear hid)
      refine room_go hk hb hfx hdi h14 ?_ (fun m hm => by simp only [entCells]; xsep hm)
      dsimp only
      rw [szA_rec2 hk6 hf k1]; rent_bvsz
  ·
    have hk4 : kindB x = 4 := kb_eq (v := dwW x 0) (c := 4) (by decide) (by assumption)
    obtain ⟨hswa, hca, hswc, hcc, htab⟩ := hind hk4
    have hA0 : RdFrom x.src (dwW x 4) .W32 ((halves g.aw).getD 0 0#32) := by
      have := srcWords_u32 hswa (j := 0) (by omega)
      rw [show dwW x 4 = dwW x 4 + BitVec.ofNat 64 (4 * 0) by simp]; exact this
    have hA0' := hA0.2
    have hC0 : RdFrom x.src (dwW x 5) .W32 ((halves g.cw).getD 0 0#32) := by
      have := srcWords_u32 hswc (j := 0) (by omega)
      rw [show dwW x 5 = dwW x 5 + BitVec.ofNat 64 (4 * 0) by simp]; exact this
    have hC0' := hC0.2
    have ba := ((halves g.aw).getD 0 0#32).isLt
    have bc := ((halves g.cw).getD 0 0#32).isLt
    have hid := fun (_ : Unit) => (⟨hb, hfx, h14, harea, hk4, htab⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hb hfx h14 harea hind hrec hk4 hswa hca hswc hcc htab ba bc
    xrun hk stops ["ib_crec_make__room"]
    all_goals (refine match hid () with
      | ⟨hb, hfx, h14, harea, hk4, htab⟩ => ?_; clear hid)
    ·
      have har := ar_of_z harea hdi (by assumption)
      have nt : hasTab x ar = false := by rw [har]; simp only [hasTab, Bool.and_false, Bool.false_and]
      refine room_go hk hb hfx hdi h14 ?_ (fun m hm => by simp only [entCells]; xsep hm)
      dsimp only
      rw [szA_ind0 hk4 nt]; rent_bvsz
    ·
      have h6 : dwW x 6 = 0#64 := by assumption
      have nt : hasTab x ar = false := by simp only [hasTab, h6, bne_self_eq_false, Bool.and_false]
      refine room_go hk hb hfx hdi h14 ?_ (fun m hm => by simp only [entCells]; xsep hm)
      dsimp only
      rw [szA_ind0 hk4 nt]; rent_bvsz
    ·
      have har := ar_of_nz harea hdi (by assumption)
      have h6 : (dwW x 6 == 0#64) = false := by assumption
      have ht : hasTab x ar = true := by
        rw [har]; simp only [hasTab, hk4, bne, h6, beq_self_eq_true, Bool.and_self, Bool.not_false]
      obtain ⟨hswt, hnf⟩ := htab ht
      have hT1 : RdFrom x.src (dwW x 6 + 4#64) .W32 ((halves g.tw).getD 1 0#32) :=
        srcWords_u32 hswt (j := 1) (by omega)
      have hT1' := hT1.2
      have bt := ((halves g.tw).getD 1 0#32).isLt
      have hid := fun (_ : Unit) => (⟨hb, hfx, hdi, h14, hk4⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hb hfx hdi h14 harea hk4 htab hA0 hA0' hC0 hC0' har h6 hswt bt
      xrun hk stops ["ib_crec_make__room"]
      all_goals (refine match hid () with
        | ⟨hb, hfx, hdi, h14, hk4⟩ => ?_; clear hid)
      refine room_go hk hb hfx hdi h14 ?_ (fun m hm => by simp only [entCells]; xsep hm)
      dsimp only
      rw [szA_ind1 hk4 ht]; rent_bvsz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `test`. -/
theorem r_test {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .test := by
  xenter hk
  obtain ⟨hb, hfx, hdi, h14, h11, h10, hax, h8, hcx⟩ := hpre
  have hb' := hb
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15⟩, hdf, hkept, hal, hstk, hsi, hrsp⟩ := hb'
  have hfx' := hfx
  obtain ⟨⟨hS, harea, hD, hdesc, hroom, htop⟩, ⟨hwS, henv, hrD, hbacc, hro, hwr⟩, hsrc, -⟩ := hfx'
  obtain ⟨hsw, hdl, hswl, hcl, hind, hrec⟩ := hsrc
  have hD' : s.regs.rsi.toBitVec = x.D := by rw [hsi]; exact hD
  simp only [frameM]
  by_cases hfit : oA x ar + szA x ar g ≤ (wsA x ar).length
  · have h6 := szA_ge x ar g
    have hwA : WrOK (bA x ar) (8 * (wsA x ar).length) := by
      cases ar
      · exact henv.2.2.2
      · exact henv.1
    have hwH : WrOK s.regs.rax.toBitVec 48 := by
      rw [hax]; exact hwA.sub (8 * oA x ar) 48 (by omega)
    have hwT : WrOK (s.regs.rax.toBitVec + 48#64) (4 * (frA x ar).length) := by
      have e : (frA x ar).length = 2 * ((wsA x ar).length - (oA x ar + 6)) := by
        simp only [frA, wsA, oA, ConLecheX86.Prove.Env.Halves.length_halves, List.length_drop]
      rw [e, hax, show topA x ar + 48#64 = bA x ar + BitVec.ofNat 64 (8 * oA x ar + 48) by
        simp only [topA, bA, oA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]]
      exact hwA.sub _ _ (by omega)
    have hwS8 : WrOK s.regs.r8.toBitVec 8 := by
      rw [h8]
      cases ar
      · exact hwS.sub 544 8 (by omega)
      · exact hwS.sub 1256 8 (by omega)
    have hr0 : RdFrom x.src s.regs.rsi.toBitVec .W32 ((dwW x 0).setWidth 32) := by
      have := (hsw 0 (by omega)).2.1
      rw [show x.D + BitVec.ofNat 64 (8 * 0) = x.D by simp] at this
      rw [hD']; exact this
    have hr0' := hr0.2
    have hr1 : RdFrom x.src (s.regs.rsi.toBitVec + 8#64) .W32 ((dwW x 1).setWidth 32) := by
      rw [hD']; exact (hsw 1 (by omega)).2.1
    have hr1' := hr1.2
    have hr3 : RdFrom x.src (s.regs.rsi.toBitVec + 24#64) .W64 (dwW x 3) := by
      rw [hD']; exact (hsw 3 (by omega)).1
    have hr3' := hr3.2
    have hd2 : RdFrom x.src (s.regs.rsi.toBitVec + 16#64) .W64 (dwW x 2) := by
      rw [hD']; exact (hsw 2 (by omega)).1
    have hd2' := hd2.2
    have hl0 : RdFrom x.src (dwW x 2) .W32 ((halves g.lw).getD 0 0#32) := by
      have := srcWords_u32 hswl (j := 0) (by omega)
      rw [show dwW x 2 = dwW x 2 + BitVec.ofNat 64 (4 * 0) by simp]; exact this
    have hl0' := hl0.2
    have hl32 := alen hroom
    have hsz : 8 * szA x ar g < 2 ^ 64 := by omega
    rw [testM_fit x ar (by omega), ← hax, ← h8]
    xrun hk
    · exfalso
      have hj : (s.regs.rcx.toBitVec >>> 3).ult s.regs.r11.toBitVec = true := by assumption
      rw [ult_room hcx h11, decide_eq_true_eq] at hj
      omega
    · xcut .lps
      · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, hdi, h14, by rw [hax], rfl, r8_lps _, Nat.zero_le _⟩
      · have e8 := slot_val s.regs.rax.toBitVec s.regs.r11.toBitVec (szA x ar g) h11 hsz
        have e0 : (BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 0)) ||| s.regs.r11.toBitVec <<< 32) =
            hdrW x ar g 0 := c0_val _ _ _ h11 (by omega)
        have e1 : ((s.regs.rax.toBitVec + 48#64 - s.regs.r10.toBitVec) >>> 3 <<< 32 |||
            BitVec.setWidth 64 (BitVec.setWidth 32 (dwW x 1))) = hdrW x ar g 1 :=
          c1_val _ _ _ (oA x ar) (by rw [hax, h10]) (by omega)
        have e3 : dwW x 3 = hdrW x ar g 3 := rfl
        rw [e8, e0, e1, e3] at hm
        unfold hid at hm
        simp only [frameM, areaM, hLps, hdr_cells, restA, List.take_zero, List.drop_zero, List.nil_append,
          Nat.add_zero, pointsToWords32_nil, emp_sepConj]
        rw [← hax, ← h8, BitVec.sub_zero, memRegion_zero, emp_sepConj]
        xsep hm
      · simp only [mu, rank]; omega
  · xrun hk
    · xend
      exact exh_out h14 h15 hdf hkept hm
    · exfalso
      have hj : (s.regs.rcx.toBitVec >>> 3).ult s.regs.r11.toBitVec = false := by assumption
      rw [ult_room hcx h11, decide_eq_false_iff_not] at hj
      have := otop hroom
      omega

end ConLecheX86.Prove.F11.Blk.CrecAny
