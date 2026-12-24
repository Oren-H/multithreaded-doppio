import ConLecheX86.F2.Prove.Lvl.Nf.Frame
import ConLecheX86.F2.Prove.Lvl.Nf.Code
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Level.Nf

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-! ## One piece of the pool as five cells -/

/-- The array with piece `e` replaced. -/
def putPc (W : List (BitVec 64)) (e : Nat) (v0 v1 v2 v3 v4 : BitVec 64) : List (BitVec 64) := W.take (5 * e) ++ ([v0, v1, v2, v3, v4] ++ W.drop (5 * e + 5))

theorem putPc_length {W : List (BitVec 64)} {e : Nat} (he : 5 * e + 5 ≤ W.length) (v0 v1 v2 v3 v4 : BitVec 64) : (putPc W e v0 v1 v2 v3 v4).length = W.length := by
  simp only [putPc, List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]; lia

theorem putPc_below {W : List (BitVec 64)} {e j : Nat} (he : 5 * e + 5 ≤ W.length) (hj : j < 5 * e) (v0 v1 v2 v3 v4 : BitVec 64) :
    (putPc W e v0 v1 v2 v3 v4).getD j 0#64 = W.getD j 0#64 := by
  simp only [putPc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [List.length_take]; lia), List.getElem?_take_of_lt hj]

theorem putPc_at {W : List (BitVec 64)} {e : Nat} (he : 5 * e + 5 ≤ W.length) (v0 v1 v2 v3 v4 : BitVec 64) :
    pcAt (putPc W e v0 v1 v2 v3 v4) e = ⟨v0, v1, v2, v3, (v4.setWidth 32).toNat, (v4 >>> 32).toNat⟩ := by
  have h : ∀ j, j < 5 → (putPc W e v0 v1 v2 v3 v4).getD (5 * e + j) 0#64 = [v0, v1, v2, v3, v4].getD j 0#64 := by
    intro j hj
    simp only [putPc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [List.length_take]; lia), List.length_take, Nat.min_eq_left (by lia), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hj)]
  unfold pcAt
  rw [show 5 * e = 5 * e + 0 from rfl, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  rfl

theorem pool_close {P : BitVec 64} {W : List (BitVec 64)} {e : Nat} (he : 5 * e + 5 ≤ W.length) (v0 v1 v2 v3 v4 : BitVec 64) :
    (P ↦₆₄* putPc W e v0 v1 v2 v3 v4) = (P ↦₆₄* W.take (5 * e)) ∗ ((At P e ↦₆₄ v0) ∗ ((At P e + 8#64) ↦₆₄ v1) ∗ ((At P e + 16#64) ↦₆₄ v2) ∗
      ((At P e + 24#64) ↦₆₄ v3) ∗ ((At P e + 32#64) ↦₆₄ v4) ∗ (At P (e + 1) ↦₆₄* W.drop (5 * e + 5))) := by
  unfold putPc
  rw [WordList.words_append, List.length_take, Nat.min_eq_left (by lia), show P + BitVec.ofNat 64 (8 * (5 * e)) = At P e by unfold At; congr 2; lia]
  simp only [List.cons_append, List.nil_append, pointsToWords64_cons, BitVec.add_assoc]
  rw [show At P (e + 1) = At P e + 40#64 from (At_succ P e).symm]
  rfl

theorem putPc_self {W : List (BitVec 64)} {e : Nat} (he : 5 * e + 5 ≤ W.length) :
    putPc W e (W.getD (5 * e) 0#64) (W.getD (5 * e + 1) 0#64) (W.getD (5 * e + 2) 0#64) (W.getD (5 * e + 3) 0#64) (W.getD (5 * e + 4) 0#64) = W := by
  have h : ∀ j, j < W.length → W.drop j = W.getD j 0#64 :: W.drop (j + 1) := by
    intro j hj
    rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  unfold putPc
  conv => rhs; rw [← List.take_append_drop (5 * e) W, h _ (by lia), h _ (by lia), h _ (by lia), h _ (by lia), h _ (by lia)]
  rfl

/-- The array around piece `e`. -/
theorem pool_open {P : BitVec 64} {W : List (BitVec 64)} {e : Nat} (he : 5 * e + 5 ≤ W.length) :
    (P ↦₆₄* W) = (P ↦₆₄* W.take (5 * e)) ∗ ((At P e ↦₆₄ W.getD (5 * e) 0#64) ∗ ((At P e + 8#64) ↦₆₄ W.getD (5 * e + 1) 0#64) ∗ ((At P e + 16#64) ↦₆₄ W.getD (5 * e + 2) 0#64) ∗
      ((At P e + 24#64) ↦₆₄ W.getD (5 * e + 3) 0#64) ∗ ((At P e + 32#64) ↦₆₄ W.getD (5 * e + 4) 0#64) ∗ (At P (e + 1) ↦₆₄* W.drop (5 * e + 5))) := by
  conv => lhs; rw [← putPc_self he]
  exact pool_close he _ _ _ _ _

/-- Words below `m` in the first `m` words. -/
theorem take_getD {W : List (BitVec 64)} {j m : Nat} (h : j < m) : (W.take m).getD j 0#64 = W.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt h]

/-- The stack area with five cells at its top. -/
theorem area40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 40#64).toNat - lo.toNat) ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8)))) := by
  have hr := r.isLt
  have e40 : (r - 40#64).toNat = r.toNat - 40 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs : ∀ (a : BitVec 64) (n : Nat), 8 + n ≤ 2 ^ 64 → memRegion a (8 + n) = memRegion a 8 ∗ memRegion (a + 8#64) n := fun a n hn => memRegion_split a 8 n hn
  rw [show r.toNat - lo.toNat = ((r - 40#64).toNat - lo.toNat) + 40 by lia, memRegion_split lo _ _ (by lia),
    show lo + BitVec.ofNat 64 ((r - 40#64).toNat - lo.toNat) = r - 40#64 by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia]
  rw [show (40 : Nat) = 8 + (8 + (8 + (8 + 8))) from rfl, hs _ _ (by decide), hs _ _ (by decide), hs _ _ (by decide), hs _ _ (by decide)]
  rw [show r - 40#64 + 8#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 32#64 + 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 24#64 + 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 16#64 + 8#64 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

namespace Add

variable [XHost]

/-- The cuts: the entry, and a round: the array, the source's place, the list's length, the comparisons left. -/
inductive Cut
  | entry
  | next (W : List (BitVec 64)) (f n b : Nat)

/-- The run's answer from here on. -/
def Rest (x : AddA) (W : List (BitVec 64)) (f n b : Nat) : Prop :=
  addL x.s (setPc x.W x.c) (pcs x.W x.s x.n) (pcs x.W x.f (x.e - x.f)) x.b = addL x.s (setPc x.W x.c) (pcs W x.s n) (pcs x.W f (x.e - f)) b

/-- What every cut keeps. -/
structure Base (x : AddA) (lo : BitVec 64) (t s : MachineData) : Prop where
  r12 : s.regs.r12 = t.regs.r12
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  rbp : s.regs.rbp.toBitVec = x.F
  rbpt : s.regs.rbp = t.regs.rbp
  area : StackArea lo t.regs.rsp.toBitVec
  need : lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat
  top : t.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64
  fr : FrameOK x.F
  wl : x.W.length = 26000
  fe : x.e ≤ x.s
  ci : ∀ i, x.c = some i → i < x.s

/-- The memory of a round; `r` is the stack pointer. -/
def Mem (x : AddA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (W : List (BitVec 64)) (f : Nat) (r : BitVec 64) : SepProp :=
  (r ↦₆₄ At (x.F + 33096#64) x.s) ∗ (((r + 8#64) ↦₆₄ At (x.F + 33096#64) f) ∗ (((r + 16#64) ↦₆₄ At (x.F + 33096#64) x.e) ∗ (memRegion (r + 24#64) 8 ∗ (((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (((r + 40#64) ↦₆₄ ra.toBitVec) ∗ (memRegion lo (r.toNat - lo.toNat) ∗ (Limits x.F ∗ (((x.F + 33096#64) ↦₆₄* W) ∗ R))))))))

def cuts (x : AddA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "lvl_nf_add"
    | .next .. => "lvl_nf_add__next"
  pre
    | .entry => fun s => s.regs = t.regs ∧ Base x lo t s ∧ addC.args x s
    | .next W f n b => fun s => Base x lo t s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbx.toBitVec = setAt x.F x.c ∧ s.regs.r13.toBitVec.toNat = b ∧
        s.regs.rax.toBitVec = At (x.F + 33096#64) (x.s + n) ∧ x.s + n ≤ 5200 ∧ f ≤ x.e ∧ SameBelow (5 * x.s) x.W W ∧ Rest x W f n b
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (addC.mem x ∗ R)))
    | .next W f _ _ => fun s => Satisfies (Mem x lo R ra t W f s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => x.e + 1
    | .next _ f _ _ => fun _ => x.e - f

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : AddA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x lo R ra t).Region (addC.Out x lo R ra t) .entry := by
  xenter hk
  obtain ⟨hreg, hB, -, -, -, hdi, hsi, hdx, hcx, h8, hn, hfe, hes, hci, h13⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hreg]
  have har := hB.area
  have hneed := hB.need
  have hdf := hB.df
  rw [← hsp] at har hneed
  have hw := (har.guard (slack := 40) (by lia)).2
  have hr := (har.guard (slack := 40) (by lia)).1
  rw [area40 (by lia)]
  xrun hk
  xcut (.next x.W x.f x.n x.b)
  · exact ⟨⟨hB.r12, hB.r14, hB.r15, hdf, hB.rbp, hB.rbpt, hB.area, hB.need, hB.top, hB.fr, hB.wl, hB.fe, hB.ci⟩, by rw [← hsp], h8, h13, hsi, hn, hfe, ⟨rfl, fun _ _ => rfl⟩, rfl⟩
  · simp only [Mem]
    rw [show addC.mem x = Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* x.W) from rfl] at hm
    rw [show s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← hdi, ← hdx, ← hcx, ← hreg]
    xsep hm
  · show x.e - x.f < x.e + 1
    lia

/-- The frame given back. -/
theorem mem_back (x : AddA) {lo : BitVec 64} (R : SepProp) (ra : Int64) (t : MachineData) (W : List (BitVec 64)) (f : Nat) (hneed : lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat) :
    Mem x lo R ra t W f (t.regs.rsp.toBitVec - 40#64) ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (addC.out x W ∗ R)) := by
  rw [area40 (by lia), show addC.out x W = Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* W) from rfl]
  unfold Mem
  rw [show t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show t.regs.rsp.toBitVec - 40#64 + 16#64 = t.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 24#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show t.regs.rsp.toBitVec - 40#64 + 32#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-- The return. -/
theorem finish {x : AddA} {lo : BitVec 64} {R : SepProp} {ra : Int64} {t s st : MachineData} {W : List (BitVec 64)} {f : Nat} (hB : Base x lo t s)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hrbx : st.regs.rbx = t.regs.rbx) (hrbp : st.regs.rbp = s.regs.rbp) (h12 : st.regs.r12 = s.regs.r12) (h14 : st.regs.r14 = s.regs.r14)
    (h15 : st.regs.r15 = s.regs.r15) (hdf : st.df = false) (hsb : SameBelow (5 * x.s) x.W W)
    (hans : match addL x.s (setPc x.W x.c) (pcs x.W x.s x.n) (pcs x.W x.f (x.e - x.f)) x.b with
      | none => st.regs.rax.toBitVec = 0#64
      | some (M, b') => st.regs.rax.toBitVec = At (x.F + 33096#64) (x.s + M.length) ∧ st.regs.r13.toBitVec.toNat = b' ∧ x.s + M.length < 5200 ∧ pcs W x.s M.length = M)
    (hm : st.dmem ⊨ Mem x lo R ra t W f (t.regs.rsp.toBitVec - 40#64)) : addC.Out x lo R ra t ⟨st, ra⟩ :=
  Proc.out_ret W (by have := hB.need; lia) hB.top hrsp hdf ⟨hrbx, hrbp.trans hB.rbpt, h14.trans hB.r14, h15.trans hB.r15⟩ ⟨h12.trans hB.r12, hsb, hans⟩
    (Satisfies.mono (mem_back x R ra t W f hB.need) hm)

/-- A weaker memory before the code. -/
theorem wk_mem {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) := fun m hm => h m (Satisfies.mono he hm)

set_option maxHeartbeats 1000000 in
/-- The end of a round: the piece stands behind the list. -/
theorem r_call (hins : insC.Meets (Kraken.Labels.label! "lvl_nf_ins")) {k : Nat} (hk : XInfixAt code k) (x : AddA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
    {W : List (BitVec 64)} {f n b : Nat} {s : MachineData} (hB : Base x lo t s) (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) (hbx : s.regs.rbx.toBitVec = setAt x.F x.c)
    (h13 : s.regs.r13.toBitVec.toNat = b) (hdi : s.regs.rdi.toBitVec = At (x.F + 33096#64) x.s) (hsi : s.regs.rsi.toBitVec = At (x.F + 33096#64) (x.s + n)) (hn : x.s + n < 5200) (hf : f < x.e)
    (hsb : SameBelow (5 * x.s) x.W W)
    (hrest : addL x.s (setPc x.W x.c) (pcs x.W x.s x.n) (pcs x.W x.f (x.e - x.f)) x.b = match ins (pcs W x.s n) (pcAt W (x.s + n)) b with
      | none => none
      | some (A, b') => addL x.s (setPc x.W x.c) A (pcs x.W (f + 1) (x.e - (f + 1))) b') :
    wpS (⸨prog|
      callq lvl_nf_ins
      testq %rax, %rax
      jne lvl_nf_add__next⸩)
      (fun s' => Runs (Host.addrOf (k + List.length b_entry + List.length b_next)) s' ((cuts x lo R ra t).Tgt (addC.Out x lo R ra t) (x.e - f)))
      (fun a s' => Runs a s' ((cuts x lo R ra t).Tgt (addC.Out x lo R ra t) (x.e - f))) s (Satisfies (Mem x lo R ra t W (f + 1) s.regs.rsp.toBitVec)) := by
  have har := hB.area
  have hneed := hB.need
  have htop := hB.top
  have hdf := hB.df
  have hF := hB.fr.top
  have hwl := hsb.1.trans hB.wl
  have hrt : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hr := (har.guard (slack := 40) (by lia)).1
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec from hsp.symm] at hr
  have hPw : WrOK (x.F + 33096#64) 208000 := hB.fr.wr.within (by rw [show x.F + 33096#64 - x.F = 33096#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hPt : (x.F + 33096#64).toNat + 208000 = x.F.toNat + 241096 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hPb : (x.F + 33096#64).toNat + 208000 < 2 ^ 64 := by lia
  have hP0 : 0 < (x.F + 33096#64).toNat := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have harb : StackArea lo (s.regs.rsp.toBitVec - 8#64) := by
    have := har.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  refine wpS_callP hins (⟨x.F + 33096#64, W, x.s, n, b⟩ : InsA) lo
    (F := (s.regs.rsp.toBitVec ↦₆₄ At (x.F + 33096#64) x.s) ∗ (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ At (x.F + 33096#64) (f + 1)) ∗ (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ At (x.F + 33096#64) x.e) ∗
      (memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗ (((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ (Limits x.F ∗ R)))))))
    ?_ hdf harb (by show lo.toNat + 8 + 8 ≤ _; lia) ⟨⟨hwl, hP0, hPb, hPw⟩, hdi, hsi, hn, h13⟩ ?_
  · rw [show insC.mem (⟨x.F + 33096#64, W, x.s, n, b⟩ : InsA) = ((x.F + 33096#64) ↦₆₄* W) from rfl]
    unfold Mem; xent
  intro W' s' ⟨g12, gsb, gans⟩
  have hsb' : SameBelow (5 * x.s) x.W W' := ⟨gsb.1.trans hsb.1, fun j hj => (gsb.2 j hj).trans (hsb.2 j hj)⟩
  rw [show insC.out (⟨x.F + 33096#64, W, x.s, n, b⟩ : InsA) W' = ((x.F + 33096#64) ↦₆₄* W') from rfl]
  have hB' : Base x lo t (afterP s s') := ⟨g12.trans hB.r12, hB.r14, hB.r15, rfl, hB.rbp, hB.rbpt, hB.area, hB.need, hB.top, hB.fr, hB.wl, hB.fe, hB.ci⟩
  dsimp only at gans
  cases hI : ins (pcs W x.s n) (pcAt W (x.s + n)) b with
  | none =>
    rw [hI] at gans hrest
    have hax : s'.regs.rax.toBitVec = 0#64 := gans
    dsimp only at hrest
    simp only [afterP]
    xstep 2
    · rename_i h; rw [hax] at h; exact absurd h (by decide)
    xrun hk
    xend
    refine finish (W := W') (f := f + 1) hB' (by show s.regs.rsp.toBitVec + 48#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl rfl rfl rfl rfl rfl hsb' ?_ ?_
    · rw [hrest]
    · rw [← hsp]; unfold Mem; xsep hm
  | some r =>
    obtain ⟨M, b'⟩ := r
    rw [hI] at gans hrest
    obtain ⟨hax, hb, hMl, hMp⟩ := (show s'.regs.rax.toBitVec = At (x.F + 33096#64) (x.s + M.length) ∧ s'.regs.r13.toBitVec.toNat = b' ∧ M.length ≤ n + 1 ∧ pcs W' x.s M.length = M from gans)
    dsimp only at hrest
    have hne := At_ne_zero hP0 hPb (show x.s + M.length ≤ 5200 by lia)
    rw [← hax] at hne
    have hax0 : (s'.regs.rax.toBitVec == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hne
    simp only [afterP]
    xstep 2
    rotate_left
    · exact absurd (by assumption) hne
    xcut (.next W' (f + 1) M.length b')
    · refine ⟨⟨hB'.r12, hB'.r14, hB'.r15, rfl, hB'.rbp, hB'.rbpt, hB'.area, hB'.need, hB'.top, hB'.fr, hB'.wl, hB'.fe, hB'.ci⟩, hsp, hbx, hb, hax, by lia, hf, hsb', ?_⟩
      unfold Rest
      rw [hMp]; exact hrest
    · unfold Mem; xsep hm
    · show x.e - (f + 1) < x.e - f
      lia

/-- The array with the round's piece behind the list. -/
def Put (x : AddA) (W : List (BitVec 64)) (f n : Nat) : List (BitVec 64) :=
  putPc W (x.s + n) (x.W.getD (5 * f) 0#64 ||| (setPc x.W x.c).g0) (x.W.getD (5 * f + 1) 0#64 ||| (setPc x.W x.c).g1) (x.W.getD (5 * f + 2) 0#64 ||| (setPc x.W x.c).g2)
    (x.W.getD (5 * f + 3) 0#64 ||| (setPc x.W x.c).g3) (x.W.getD (5 * f + 4) 0#64)

omit [XHost] in
/-- The function's round. -/
theorem rest_step {x : AddA} {W : List (BitVec 64)} {f n b : Nat} (hwl : W.length = 26000) (hn : x.s + n < 5200) (hf : f < x.e) (hrest : Rest x W f n b) :
    addL x.s (setPc x.W x.c) (pcs x.W x.s x.n) (pcs x.W x.f (x.e - x.f)) x.b = match ins (pcs (Put x W f n) x.s n) (pcAt (Put x W f n) (x.s + n)) b with
      | none => none
      | some (A, b') => addL x.s (setPc x.W x.c) A (pcs x.W (f + 1) (x.e - (f + 1))) b' := by
  have h1 : pcs (Put x W f n) x.s n = pcs W x.s n := pcs_congr fun j _ h2 => putPc_below (by lia) h2 _ _ _ _ _
  have h2 : pcAt (Put x W f n) (x.s + n) = (pcAt x.W f).join (setPc x.W x.c) := by
    unfold Put; rw [putPc_at (by lia)]; rfl
  rw [hrest, h1, h2, show x.e - f = (x.e - (f + 1)) + 1 by lia, pcs_succ, addL, ite_eq_left (by rw [pcs_length]; exact hn)]
  cases ins (pcs W x.s n) ((pcAt x.W f).join (setPc x.W x.c)) b with
  | none => rfl
  | some r => rfl

set_option maxHeartbeats 4000000 in
/-- A round. -/
theorem r_next (hins : insC.Meets (Kraken.Labels.label! "lvl_nf_ins")) {k : Nat} (hk : XInfixAt code k) (x : AddA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
    (W : List (BitVec 64)) (f n b : Nat) : (cuts x lo R ra t).Region (addC.Out x lo R ra t) (.next W f n b) := by
  xenter hk
  obtain ⟨hB, hsp, hbx, h13, hax, hn, hfe, hsb, hrest⟩ := hpre
  have har := hB.area
  have hneed := hB.need
  have htop := hB.top
  have hdf := hB.df
  have hbp := hB.rbp
  have hes := hB.fe
  have hci := hB.ci
  have hwl := hsb.1.trans hB.wl
  have hF := hB.fr.top
  have hw := (har.guard (slack := 40) (by lia)).2
  have hr := (har.guard (slack := 40) (by lia)).1
  rw [← hsp] at hw hr
  have hrt : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hFr : RdOK (x.F + 304#64) 8 := (RdOK.of_wr hB.fr.wr).within (by rw [show x.F + 304#64 - x.F = 304#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hFz : RdOK x.F 32 := (RdOK.of_wr hB.fr.wr).within (by rw [BitVec.sub_self]; decide)
  have hPw : WrOK (x.F + 33096#64) 208000 := hB.fr.wr.within (by rw [show x.F + 33096#64 - x.F = 33096#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hPt : (x.F + 33096#64).toNat + 208000 = x.F.toNat + 241096 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hlim : x.F + 241056#64 = At (x.F + 33096#64) 5199 := by unfold At; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Mem, Limits]
  rw [hlim]
  generalize hP : x.F + 33096#64 = P at *
  rw [← hbp] at hFr hFz ⊢
  have hPb : P.toNat + 208000 < 2 ^ 64 := by lia
  have hP0 : 0 < P.toNat := by rw [← hP, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  xstep 3
  ·
    rename_i hlt
    rw [hax, BitVec.ult_eq_decide, decide_eq_true_eq, At_toNat hPb (by lia), At_toNat hPb (by lia)] at hlt
    xrun hk
    xend
    refine finish (W := W) (f := f) hB (by show s.regs.rsp.toBitVec + 48#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl rfl rfl rfl rfl hdf hsb ?_ ?_
    · rw [hrest]
      have hnone : addL x.s (setPc x.W x.c) (pcs W x.s n) (pcs x.W f (x.e - f)) b = none := by
        have hl : ¬ x.s + (pcs W x.s n).length < 5200 := by rw [pcs_length]; lia
        cases hL : pcs x.W f (x.e - f) with
        | nil => rw [addL, ite_eq_right hl]
        | cons p L => rw [addL, ite_eq_right hl]
      rw [hnone]
    · rw [← hsp]
      simp only [Mem, Limits]
      rw [hlim, hP, ← hbp]; xsep hm
  rename_i hlt
  rw [hax, BitVec.ult_eq_decide, decide_eq_false_iff_not, At_toNat hPb (by lia), At_toNat hPb (by lia)] at hlt
  xstep 3
  ·
    rename_i he
    have hfe2 : f = x.e := (At_inj hPb (by lia) (by lia)).mp he
    xrun hk
    xend
    refine finish (W := W) (f := f) hB (by show s.regs.rsp.toBitVec + 48#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl rfl rfl rfl rfl hdf hsb ?_ ?_
    · rw [hrest, hfe2, Nat.sub_self, pcs_zero, addL, ite_eq_left (by rw [pcs_length]; lia)]
      refine ⟨?_, h13, by rw [pcs_length]; lia, by rw [pcs_length]⟩
      rw [pcs_length, hP]; exact hax
    · rw [← hsp]
      simp only [Mem, Limits]
      rw [hlim, hP, ← hbp]; xsep hm
  rename_i he
  have hfe' : f < x.e := by
    rcases Nat.lt_or_ge f x.e with h | h
    · exact h
    · rw [show f = x.e by lia, beq_self_eq_true] at he; cases he
  have hW5 : 5 * (x.s + n) + 5 ≤ W.length := by rw [hwl]; lia
  have htl : (W.take (5 * (x.s + n))).length = 5 * (x.s + n) := by rw [List.length_take]; lia
  have hPr : RdOK P (40 * (x.s + n)) := (RdOK.of_wr hPw).within (by rw [BitVec.sub_self]; show 0 + _ ≤ _; lia)
  have ef : (BitVec.ofNat 64 (40 * f)).toNat = 40 * f := by rw [BitVec.toNat_ofNat]; lia
  have hwe : WrOK s.regs.rax.toBitVec 40 := hPw.within (by rw [hax]; unfold At; rw [show P + BitVec.ofNat 64 (40 * (x.s + n)) - P = BitVec.ofNat 64 (40 * (x.s + n)) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
  rw [pool_open hW5, ← hax]
  have hTg : ∀ j, j < 5 * (x.s + n) → (W.take (5 * (x.s + n))).getD j 0#64 = W.getD j 0#64 := fun j hj => take_getD hj
  generalize hT : W.take (5 * (x.s + n)) = T at htl hTg ⊢
  have hix : ∀ {i : Nat}, i < x.s → ∀ {j : Nat}, j < 5 → T.getD (5 * i + j) 0#64 = x.W.getD (5 * i + j) 0#64 := by
    intro i hi j hj
    rw [hTg _ (by lia), hsb.2 _ (by lia)]
  have hfs : f < x.s := by lia
  have ix0 : ∀ {i : Nat}, i < 5200 → (BitVec.ofNat 64 (40 * i)).toNat / 8 = 5 * i + 0 := by intro i hi; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia
  have ix1 : ∀ {i : Nat}, i < 5200 → (BitVec.ofNat 64 (40 * i) + 8#64).toNat / 8 = 5 * i + 1 := by intro i hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have ix2 : ∀ {i : Nat}, i < 5200 → (BitVec.ofNat 64 (40 * i) + 16#64).toNat / 8 = 5 * i + 2 := by intro i hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have ix3 : ∀ {i : Nat}, i < 5200 → (BitVec.ofNat 64 (40 * i) + 24#64).toNat / 8 = 5 * i + 3 := by intro i hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have ix4 : ∀ {i : Nat}, i < 5200 → (BitVec.ofNat 64 (40 * i) + 32#64).toNat / 8 = 5 * i + 4 := by intro i hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have hn' : x.s + n < 5200 := by lia
  have hsb1 : SameBelow (5 * x.s) x.W (Put x W f n) := ⟨(putPc_length hW5 _ _ _ _ _).trans hsb.1, fun j hj => (putPc_below hW5 (by lia) _ _ _ _ _).trans (hsb.2 j hj)⟩
  have hrs := rest_step hwl hn' hfe' hrest
  have hmem' : ((P ↦₆₄* T) ∗ ((At P (x.s + n) ↦₆₄ (x.W.getD (5 * f + 0) 0#64 ||| (setPc x.W x.c).g0)) ∗ ((At P (x.s + n) + 8#64) ↦₆₄ (x.W.getD (5 * f + 1) 0#64 ||| (setPc x.W x.c).g1)) ∗
      ((At P (x.s + n) + 16#64) ↦₆₄ (x.W.getD (5 * f + 2) 0#64 ||| (setPc x.W x.c).g2)) ∗ ((At P (x.s + n) + 24#64) ↦₆₄ (x.W.getD (5 * f + 3) 0#64 ||| (setPc x.W x.c).g3)) ∗
      ((At P (x.s + n) + 32#64) ↦₆₄ x.W.getD (5 * f + 4) 0#64) ∗ (At P (x.s + n + 1) ↦₆₄* W.drop (5 * (x.s + n) + 5)))) = (P ↦₆₄* Put x W f n) := by
    rw [← hT]; exact (pool_close hW5 _ _ _ _ _).symm
  rw [← hax] at hmem'
  have rT : ∀ {P' F : SepProp} (i c j : Nat), c = 8 * j → 5 * i + j < T.length → (P' ⊢ (P ↦₆₄* T) ∗ F) →
      X86WP.MemRd (Satisfies P') (P + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 c) .W64 (T.getD (5 * i + j) 0#64) := by
    intro P' F i c j hc hj h
    have e : (P + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 c - P).toNat = 8 * (5 * i + j) := by
      rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat]; lia
    have r := MemRd.of_words64_in h e (by lia) (by lia)
    rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 8)] at r
  have rT0 : ∀ {P' F : SepProp} (i : Nat), 5 * i + 0 < T.length → (P' ⊢ (P ↦₆₄* T) ∗ F) →
      X86WP.MemRd (Satisfies P') (P + BitVec.ofNat 64 (40 * i)) .W64 (T.getD (5 * i + 0) 0#64) := by
    intro P' F i hj h
    have r := rT i 0 0 rfl hj h
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at r
  cases hc : x.c with
  | none =>
    rw [hc] at hbx
    have hbx' : s.regs.rbx.toBitVec = s.regs.rbp.toBitVec := hbx.trans hbp.symm
    rw [show (s.regs.rbp.toBitVec ↦₆₄* [0#64, 0#64, 0#64, 0#64]) = (s.regs.rbx.toBitVec ↦₆₄* [0#64, 0#64, 0#64, 0#64]) by rw [hbx']]
    rw [← hbx'] at hFz
    have hC0 : ([0#64, 0#64, 0#64, 0#64] : List (BitVec 64)).getD 0 0#64 = (setPc x.W x.c).g0 := by rw [hc]; rfl
    have hC1 : ([0#64, 0#64, 0#64, 0#64] : List (BitVec 64)).getD 1 0#64 = (setPc x.W x.c).g1 := by rw [hc]; rfl
    have hC2 : ([0#64, 0#64, 0#64, 0#64] : List (BitVec 64)).getD 2 0#64 = (setPc x.W x.c).g2 := by rw [hc]; rfl
    have hC3 : ([0#64, 0#64, 0#64, 0#64] : List (BitVec 64)).getD 3 0#64 = (setPc x.W x.c).g3 := by rw [hc]; rfl
    unfold At
    xstep 2
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT0 f (by lia) (by xent)) (fun rf => ?_)
    xstep 3
    clear rf
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT f 8 1 rfl (by lia) (by xent)) (fun rf => ?_)
    xstep 3
    clear rf
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT f 16 2 rfl (by lia) (by xent)) (fun rf => ?_)
    xstep 3
    clear rf
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT f 24 3 rfl (by lia) (by xent)) (fun rf => ?_)
    xstep 3
    clear rf
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT f 32 4 rfl (by lia) (by xent)) (fun rf => ?_)
    xrun hk
    clear rf
    rw [(show T.getD (5 * f) 0#64 = x.W.getD (5 * f + 0) 0#64 from hix hfs (j := 0) (by decide)), hix hfs (by decide), hix hfs (by decide), hix hfs (by decide), hix hfs (by decide),
      hC0, hC1, hC2, hC3]
    refine wk_mem ?_ (r_call hins hk x lo R ra t (W := Put x W f n) (n := n) (b := b)
      ⟨hB.r12, hB.r14, hB.r15, hdf, hB.rbp, hB.rbpt, hB.area, hB.need, hB.top, hB.fr, hB.wl, hB.fe, hB.ci⟩ hsp (by rw [hc]; exact hbx) h13 (by rw [hP]; rfl) (by rw [hP]; exact hax) hn' hfe' hsb1 hrs)
    show _ ⊢ Mem x lo R ra t (Put x W f n) (f + 1) s.regs.rsp.toBitVec
    unfold Mem Limits
    rw [hP, ← hmem', hlim, ← At_succ, show (x.F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) = (s.regs.rbx.toBitVec ↦₆₄* [0#64, 0#64, 0#64, 0#64]) by rw [hbx]; rfl, ← hbp,
      show At P 5199 = P + 207960#64 from rfl]
    unfold At
    xent
  | some i =>
    rw [hc] at hbx
    have his := hci i hc
    have hbx' : s.regs.rbx = ⟨P + BitVec.ofNat 64 (40 * i)⟩ := UInt64.toBitVec_inj.mp (by rw [hbx]; show At (x.F + 33096#64) i = _; rw [hP]; rfl)
    have hC0 : x.W.getD (5 * i + 0) 0#64 = (setPc x.W x.c).g0 := by rw [hc]; rfl
    have hC1 : x.W.getD (5 * i + 1) 0#64 = (setPc x.W x.c).g1 := by rw [hc]; rfl
    have hC2 : x.W.getD (5 * i + 2) 0#64 = (setPc x.W x.c).g2 := by rw [hc]; rfl
    have hC3 : x.W.getD (5 * i + 3) 0#64 = (setPc x.W x.c).g3 := by rw [hc]; rfl
    have ei : (BitVec.ofNat 64 (40 * i)).toNat = 40 * i := by rw [BitVec.toNat_ofNat]; lia
    rw [hbx']
    unfold At
    xstep 2
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT0 f (by lia) (by xent)) (fun rf => ?_)
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT0 i (by lia) (by xent)) (fun ri => ?_)
    xstep 3
    clear rf ri
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT f 8 1 rfl (by lia) (by xent)) (fun rf => ?_)
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT i 8 1 rfl (by lia) (by xent)) (fun ri => ?_)
    xstep 3
    clear rf ri
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT f 16 2 rfl (by lia) (by xent)) (fun rf => ?_)
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT i 16 2 rfl (by lia) (by xent)) (fun ri => ?_)
    xstep 3
    clear rf ri
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT f 24 3 rfl (by lia) (by xent)) (fun rf => ?_)
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT i 24 3 rfl (by lia) (by xent)) (fun ri => ?_)
    xstep 3
    clear rf ri
    refine ConLecheX86.F2.Store.Given.wpS_rd (rT f 32 4 rfl (by lia) (by xent)) (fun rf => ?_)
    xrun hk
    clear rf
    rw [(show T.getD (5 * f) 0#64 = x.W.getD (5 * f + 0) 0#64 from hix hfs (j := 0) (by decide)), hix hfs (by decide), hix hfs (by decide), hix hfs (by decide), hix hfs (by decide),
      (show T.getD (5 * i) 0#64 = x.W.getD (5 * i + 0) 0#64 from hix his (j := 0) (by decide)), hix his (by decide), hix his (by decide), hix his (by decide), hC0, hC1, hC2, hC3]
    refine wk_mem ?_ (r_call hins hk x lo R ra t (W := Put x W f n) (n := n) (b := b)
      ⟨hB.r12, hB.r14, hB.r15, hdf, hB.rbp, hB.rbpt, hB.area, hB.need, hB.top, hB.fr, hB.wl, hB.fe, hB.ci⟩ hsp (by rw [hc, setAt, hP]; rfl) h13 (by rw [hP]; rfl) (by rw [hP]; exact hax) hn' hfe' hsb1 hrs)
    show _ ⊢ Mem x lo R ra t (Put x W f n) (f + 1) s.regs.rsp.toBitVec
    unfold Mem Limits
    rw [hP, ← hmem', hlim, ← At_succ, ← hbp, show At P 5199 = P + 207960#64 from rfl]
    unfold At
    xent

/-- **`lvl_nf_add` meets its contract.** -/
theorem add_meets {k : Nat} (hk : XInfixAt code k) (hins : insC.Meets (Kraken.Labels.label! "lvl_nf_ins")) : addC.Meets (Kraken.Labels.label! "lvl_nf_add") := by
  intro x lo R ra t hdf har hneed hr hargs hm
  have hargs' := hargs
  obtain ⟨hfr, hwl, hbp, -, -, -, -, -, -, -, hes, hci, -⟩ := hargs'
  exact (cuts x lo R ra t).runs_label (fun
    | .entry => r_entry hk x lo R ra t
    | .next W f n b => r_next hins hk x lo R ra t W f n b) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, hdf, hbp, rfl, har, hneed, hr, hfr, hwl, hes, hci⟩, hargs⟩ hm

end Add

end ConLecheX86.F2.Prove.Lvl.Nf
