import ConLecheX86.F2.Prove.F1.Gap.FrFrame
import X86WP.Loop.Tactic
import ConLecheX86.Isa.Bits
import ConLecheX86.Prove.F0.LayoutVals
import ConLecheX86.Prove.View.EntryLogs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16
open ConLecheX86.Prove.F1.FrParseC16
open_if_ns ConLecheX86.F2.Prove.F1.FrParseC16
open ConLecheX86.F2.Prove.Twin

open ConLecheX86.Model.Renum
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.Prove.F1.RenumLines (headStepR lineStepR linesR streamR streamR_cons linesR_append)

namespace ConLecheX86.F2.Prove.F1.Gap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The cut states of `fr_parse`. -/
inductive FCut (V : Tables2) (W : RestView) where
  | entry
  | fits (e : Nat) (G : FarImg)
  | scan (a : Nat) (L : ListS) (e : Nat)
  | split (qo : Nat) (L : ListS) (e : Nat)
  | ctest (qo i : Nat) (T : List (BitVec 8)) (L : ListS) (e : Nat)
  | lf (qo : Nat) (T : List (BitVec 8)) (L : ListS) (e : Nat)
  | done (p' : PState) (m' r' : RenMap) (q' : PImg V W) (b' : Bool) (c' : BitVec 64 × BitVec 64 × BitVec 64) (ws' : List (BitVec 64))

/-- The word `S_SMALL`, the list's words before the size is written (`G`: the place stands, the counters are 0), the area cut at `2 ^ e` slots. -/
def HeadPart (x : FrArgsG V W) (S : BitVec 64) (G : FarImg) (e : Nat) : SepProp :=
  ((S + 2184#64) ↦₆₄ x.sm) ∗ G.words S ∗ (x.far ↦₆₄* x.ws.take (2 * 2 ^ e)) ∗
    ((x.far + BitVec.ofNat 64 (16 * 2 ^ e)) ↦₆₄* x.ws.drop (2 * 2 ^ e))

/-- The cut table of `fr_parse`, for the callees' grant `dc`, the ghost `x`, the caller's frame `R`, the return
address `ra` and the entry state `t`. -/
def fcuts (room : Room) (dc : Nat) (x : FrArgsG V W) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (FCut V W) where
  lab
    | .entry => "fr_parse"
    | .fits .. => "fr_parse__fits"
    | .scan .. => "fr_parse__scan"
    | .split .. => "fr_parse__split"
    | .ctest .. => "fr_parse__ctest"
    | .lf .. => "fr_parse__lf"
    | .done .. => "fr_parse__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (frParseG V W room).args x s ∧ (frParseG V W room).acc x s ∧
        StackAt (dc + 48) s.regs.rsp.toBitVec ∧ dc + 56 < 2 ^ 64 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi
    | .fits e G => fun s => (G.base = x.far ∧ G.cN = 0#64 ∧ G.cL = 0#64 ∧ G.cE = 0#64) ∧ t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi.toBitVec = x.a.base ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.B.length ∧ 0 < x.a.B.length ∧
        (frParseG V W room).args x t ∧ (frParseG V W room).acc x t ∧ StackAt (dc + 48) t.regs.rsp.toBitVec ∧ dc + 56 < 2 ^ 64 ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (2 ^ e) ∧ e ≤ farTop x.sm ∧ (10 ≤ e ∨ e = 0)
    | .scan a L e => fun s => FrRegsG dc x t s ∧ ListAt x L e ∧ 65 ≤ x.a.B.length ∧ a + 65 ≤ x.a.B.length ∧
        s.regs.rax.toBitVec = x.a.base + BitVec.ofNat 64 a ∧ s.regs.r12.toBitVec = x.a.base
    | .split qo L e => fun s => FrRegsG dc x t s ∧ ListAt x L e ∧ SplitPt x.a.B qo ∧ qo ≤ x.a.B.length ∧
        s.regs.r12.toBitVec = x.a.base + BitVec.ofNat 64 qo
    | .ctest qo i T L e => fun s => FrRegsG dc x t s ∧ ListAt x L e ∧ SplitPt x.a.B qo ∧ qo ≤ x.a.B.length ∧
        s.regs.r12.toBitVec = x.a.base + BitVec.ofNat 64 qo ∧ x.a.B.length - qo + 65 ≤ x.a.pb ∧
        i ≤ x.a.B.length - qo ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (x.a.B.length - qo - i) ∧
        s.regs.rsi.toBitVec = x.a.base + BitVec.ofNat 64 (qo + i) ∧
        s.regs.rdi.toBitVec = x.a.tb + BitVec.ofNat 64 i ∧
        T.length = x.a.pb ∧ T.take i = (x.a.B.drop qo).take i
    | .lf qo T L e => fun s => FrRegsG dc x t s ∧ ListAt x L e ∧ SplitPt x.a.B qo ∧ qo ≤ x.a.B.length ∧
        s.regs.r12.toBitVec = x.a.base + BitVec.ofNat 64 qo ∧ x.a.B.length - qo + 65 ≤ x.a.pb ∧
        s.regs.rdi.toBitVec = x.a.tb + BitVec.ofNat 64 (tailOf x.a.B qo).length ∧
        T.length = x.a.pb ∧ T.take (tailOf x.a.B qo).length = tailOf x.a.B qo
    | .done p' m' r' q' b' c' ws' => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
        s.df = false ∧ Kept t s ∧ StackAt (dc + 48) t.regs.rsp.toBitVec ∧ dc + 56 < 2 ^ 64 ∧
        streamR (applyLineMF2 room) (x.a.p, x.m) (splitLines (bytesU x.a.B)) = .ok (p', m') ∧
        (GapOK p' r' q'.img q'.ids b' ∧ V.ok p'.st q'.img q'.vi ∧ W.ok p' q'.wi) ∧
        PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.a.q.img q'.img ∧ W.keep x.a.q.wi q'.wi ∧
        ConLecheX86.Prove.Twin.IdKeepW x.a.q.ids q'.ids ∧ ws'.length = x.ws.length ∧ (b' = false → m' = r' ∧ c' = (0#64, 0#64, 0#64) ∧ AreaFree ws')
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 48)) (dc + 48) ∗ ((frParseG V W room).pre x t.noMem ∗ R))
    | .fits e G => fun s => Satisfies (FrMemG dc x (HeadPart x t.regs.r14.toBitVec G e ∗ R) ra t (memRegion x.a.tb x.a.pb) x.a.q false s.regs.rsp.toBitVec)
    | .scan _ L _ => fun s => Satisfies (FrMemG dc x (ListPart x t.regs.r14.toBitVec L ∗ R) ra t (memRegion x.a.tb x.a.pb) x.a.q false s.regs.rsp.toBitVec)
    | .split _ L _ => fun s => Satisfies (FrMemG dc x (ListPart x t.regs.r14.toBitVec L ∗ R) ra t (memRegion x.a.tb x.a.pb) x.a.q false s.regs.rsp.toBitVec)
    | .ctest _ _ T L _ => fun s => Satisfies (FrMemG dc x (ListPart x t.regs.r14.toBitVec L ∗ R) ra t (x.a.tb ↦ₛ T) x.a.q false s.regs.rsp.toBitVec)
    | .lf _ T L _ => fun s => Satisfies (FrMemG dc x (ListPart x t.regs.r14.toBitVec L ∗ R) ra t (x.a.tb ↦ₛ T) x.a.q false s.regs.rsp.toBitVec)
    | .done _ _ _ q' b' c' ws' => fun s => Satisfies (FrMemG dc x (AreaPart x t.regs.r14.toBitVec c' ws' ∗ R) ra t (memRegion x.a.tb x.a.pb) q' b' s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 * x.a.B.length + 11
    | .fits .. => fun _ => 2 * x.a.B.length + 10
    | .scan a _ _ => fun _ => x.a.B.length + 4 + a
    | .split _ _ _ => fun _ => x.a.B.length + 3
    | .ctest qo i _ _ _ => fun _ => 2 + (x.a.B.length - qo - i)
    | .lf _ _ _ _ => fun _ => 1
    | .done .. => fun _ => 0

/-- The contract's cells but the area's. -/
def Rest0 (x : FrArgsG V W) (t : MachineData) : SepProp :=
  (x.a.base ↦ᵣ x.a.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.a.tb) ∗ ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.a.pb) ∗ memRegion x.a.tb x.a.pb ∗
    (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗ PCellsS V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.a.q false

/-- The memory after the prologue, with any part `A` beside the parse state's cells. -/
theorem mem_entryA {dc : Nat} (hdc : dc + 56 < 2 ^ 64) {x : FrArgsG V W} {A R : SepProp} {ra : Int64} {t : MachineData} {r : BitVec 64} :
    ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dc + 16)) (dc + 16) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (r ↦₆₄ ra.toBitVec) ∗ Rest0 x t ∗ (A ∗ R) ⊢
      FrMemG dc x (A ∗ R) ra t (memRegion x.a.tb x.a.pb) x.a.q false (r - 40#64) := by
  have e : r - 32#64 = (r - 40#64) + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : r - 24#64 = (r - 40#64) + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 16#64 = (r - 40#64) + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 8#64 = (r - 40#64) + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, grant_fh _ _ (by lia), e1, e2, e3]
  simp only [FrMemG, Rest0]
  rw [e4]
  xent

/-- What the head asks the length for: `b` with `2 ^ (b + 1)` slots, `2 ^ 10` at least. -/
theorem size_log {n : Nat} (hn : n < 2 ^ 64) : ∃ b, 9 ≤ b ∧ b ≤ 59 ∧
    63#64 - (BitVec.ofNat 64 n >>> 4 ||| 1023#64).clz = BitVec.ofNat 64 b := by
  have hne : BitVec.ofNat 64 n >>> 4 ||| 1023#64 ≠ 0#64 := by
    intro e
    have h := congrArg (fun a : BitVec 64 => a.getLsbD 0) e
    simp at h
  have ht := ConLecheX86.Prove.F0.Layout.bsr_toNat hne
  have hor : (BitVec.ofNat 64 n >>> 4 ||| 1023#64).toNat = n / 16 ||| 1023 := by
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]; rfl
  rw [hor] at ht
  have h1 : 2 ^ 9 ≤ n / 16 ||| 1023 := Nat.le_trans (by decide) (Nat.right_le_or)
  have h2 : n / 16 ||| 1023 < 2 ^ 60 := Nat.or_lt_two_pow (by lia) (by decide)
  refine ⟨Nat.log2 (n / 16 ||| 1023), ConLecheX86.Prove.View.le_log2_of_le 9 h1, ConLecheX86.Prove.View.log2_le_of_lt 59 h2, ?_⟩
  rw [← ht, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem size_shift : ∀ b, b ≤ 59 → 2#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.ofNat 64 b)).toNat &&& 63) = BitVec.ofNat 64 (2 ^ (b + 1)) := by
  intro b hb
  have : ∀ b : Fin 60, 2#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.ofNat 64 b.val)).toNat &&& 63) = BitVec.ofNat 64 (2 ^ (b.val + 1)) := by decide
  exact this ⟨b, by lia⟩

/-- One piece of an assertion weakened. -/
theorem frame_ent {P A B F Q : SepProp} (hab : A ⊢ B) (e : P ⊢ A ∗ F) (h2 : B ∗ F ⊢ Q) : P ⊢ Q :=
  entails_trans e (entails_trans (sepConj_mono_left hab) h2)

/-- The list's words and the area's: the area between two streams. -/
theorem words_area (S far : BitVec 64) (G : FarImg) (ws : List (BitVec 64)) : G.words S ∗ (far ↦₆₄* ws) ⊢ AreaCells S far (G.cN, G.cL, G.cE) ws := by
  unfold FarImg.words AreaCells
  have h1 := three_region (S + 3720#64) G.mask G.room G.base
  have h2 := three_region (S + 3776#64) G.bN G.bL G.bE
  rw [show S + 3720#64 + 8#64 = S + 3728#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show S + 3720#64 + 16#64 = S + 3736#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  rw [show S + 3776#64 + 8#64 = S + 3784#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show S + 3776#64 + 16#64 = S + 3792#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono h1 (sepConj_mono_left h2))
  ac_rfl

set_option maxHeartbeats 4000000 in
theorem fr_entryG {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.FrParse.code k) (room : Room) (dc : Nat) (x : FrArgsG V W) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (fcuts room dc x R ra t).Region ((frParseG V W room).Outcome (dc + 48) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hstk0, hdc, hdi0, hsi0⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hdi, hsi, hBl, hst, hfree, hfar, hlen⟩ := hargs
  obtain ⟨hrB, hrT, hrP, hrtb, hwtb, hrN, hacc, hwS, hwfar, hNa⟩ := hacc0
  have hstk : StackAt (dc + 48) t.regs.rsp.toBitVec := by rw [← hsp]; exact hstk0
  obtain ⟨hsr, hsw⟩ := hstk0
  have hrS := RdOK.of_wr hwS
  intro m hm
  obtain ⟨G, g1, g2, g3, hm'⟩ := area_open (S := t.regs.r14.toBitVec) (far := x.far) (ws := x.ws) (N := 0) (by lia)
    (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 48)) (dc + 48) ∗ Rest0 x t ∗ ((t.regs.r14.toBitVec + 2184#64) ↦₆₄ x.sm) ∗ R)
    (Satisfies.mono (by simp only [frParseG, Rest0, MachineData.noMem]; xent) hm)
  simp only [Nat.mul_zero, List.take_zero, List.drop_zero, BitVec.add_zero, pointsToWords64_nil, emp_sepConj] at hm'
  clear hm
  revert m
  intro m hm
  refine (?_ : wpS _ _ _ s (Satisfies _)) m hm
  rw [← h14]
  simp only [FarImg.words]
  obtain ⟨b, hb1, hb2, hb3⟩ := size_log hBl
  have hsize : 2#64 <<< ((BitVec.extractLsb' 0 8 (63#64 - BitVec.clz (s.regs.rsi.toBitVec >>> 4 ||| 1023#64))).toNat &&& 63) = BitVec.ofNat 64 (2 ^ (b + 1)) := by
    rw [hsi, hb3]; exact size_shift b hb2
  have hfar' : x.far = s.regs.r14.toBitVec + (if x.sm = 0#64 then 180388626432#64 else 8053063680#64) := by rw [hfar]; rfl
  have hbound : ∀ c, c ≤ 60 → (BitVec.ofNat 64 (2 ^ c)).ult (2#64 <<< ((BitVec.extractLsb' 0 8 (63#64 - BitVec.clz (s.regs.rsi.toBitVec >>> 4 ||| 1023#64))).toNat &&& 63)) = false → b + 1 ≤ c := by
    intro c hc h
    have h1 : 2 ^ (b + 1) ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) (by lia)
    have h2 : 2 ^ c ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hc
    rw [hsize, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia), decide_eq_false_iff_not] at h
    exact (Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_not_lt h)
  have hn0 : (s.regs.rsi.toBitVec == 0#64) = false → 0 < x.a.B.length := fun hz => Nat.pos_of_ne_zero fun h => by rw [hsi, h] at hz; simp at hz
  have hargs' : (frParseG V W room).args x t := ⟨by show t.regs.rdi.toBitVec = _; rw [← hdi0]; exact hdi, by show t.regs.rsi.toBitVec = _; rw [← hsi0]; exact hsi, hBl, hst, hfree, by rw [← h14]; exact hfar, hlen⟩
  have hacc' : (frParseG V W room).acc x t := ⟨hrB, by rw [← h14]; exact hrT, by rw [← h14]; exact hrP, hrtb, hwtb, hrN, by rw [← h14, ← h15]; exact hacc, by rw [← h14]; exact hwS, hwfar, by rw [← h14]; exact hNa⟩
  have hcells : ∀ (e : Nat), 2 * 2 ^ e ≤ x.ws.length → ∀ m : DataMem, m ⊨ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (dc + 16)) (dc + 16) ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Rest0 x t ∗ (((s.regs.r14.toBitVec + 2184#64) ↦₆₄ x.sm) ∗ ({ G with base := x.far } : FarImg).words s.regs.r14.toBitVec ∗ (x.far ↦₆₄* x.ws)) ∗ R →
      m ⊨ FrMemG dc x (HeadPart x t.regs.r14.toBitVec { G with base := x.far } e ∗ R) ra t (memRegion x.a.tb x.a.pb) x.a.q false (s.regs.rsp.toBitVec - 40#64) := by
    intro e he m hm
    rw [hsp, h13, h12, hbp, hbx, h14, area_cut x.far (N := 2 ^ e) he] at hm
    rw [hsp]
    refine Satisfies.mono (mem_entryA hdc (A := HeadPart x t.regs.r14.toBitVec { G with base := x.far } e)) ?_
    simp only [HeadPart]
    xsep hm
  xrun hk
  ·
    rename_i hz
    have hB : x.a.B = [] := by
      have h0 : x.a.B.length = 0 := by
        rw [hsi] at hz
        have := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_ofNat] at this
        lia
      exact List.eq_nil_of_length_eq_zero h0
    xcut (.done x.a.p x.m x.m x.a.q false (0#64, 0#64, 0#64) x.ws)
    · exact ⟨by rw [hsp], h14, h15, (by first | rfl | exact hdf), hkept, hstk, hdc, by rw [hB]; rfl, hst, by rw [← h14, ← h15]; exact hacc, Grow2.refl _, W.keep_refl _,
        ConLecheX86.Prove.Twin.IdKeepW.refl' _, rfl, fun _ => ⟨rfl, rfl, hfree⟩⟩
    · rw [hsp, h13, h12, hbp, hbx, h14] at hm
      rw [hsp]
      refine Satisfies.mono (entails_trans ?_ (mem_entryA hdc (A := AreaPart x t.regs.r14.toBitVec (0#64, 0#64, 0#64) x.ws))) hm
      have hw := words_area t.regs.r14.toBitVec x.far G x.ws
      rw [g1, g2, g3] at hw
      unfold AreaPart
      refine frame_ent (F := ?f) hw ?e ?_
      case e => simp only [FarImg.words]; xent
      xent
    · lia
  · intro e
    have h := congrArg (fun a : BitVec 64 => a.getLsbD 0) (show s.regs.rsi.toBitVec >>> 4 ||| 1023#64 = 0#64 from e)
    simp at h
  ·
    rename_i hsm hu
    have hplace : (if x.sm = 0#64 then 180388626432#64 else 8053063680#64) = 8053063680#64 := ite_eq_right (by simpa using hsm)
    have htop : farTop x.sm = 25 := ite_eq_right (by simpa using hsm)
    have hb : b + 1 ≤ 25 := hbound 25 (by lia) hu
    xcut (.fits (b + 1) { G with base := x.far })
    · exact ⟨⟨rfl, g1, g2, g3⟩, by rw [hsp], by show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14, h15, (by first | rfl | exact hdf), hkept, hdi, hsi, hn0 (by assumption), hargs', hacc', hstk, hdc, (by first | trivial | exact hsize), (by rw [htop]; first | trivial | lia | decide), (by first | trivial | lia | decide)⟩
    · refine hcells (b + 1) (by rw [hlen, htop]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by lia))) _ ?_
      simp only [FarImg.words]
      rw [hfar', hplace]
      rw [hfar', hplace] at hm
      xsep hm
    · lia
  ·
    rename_i hsm _ _ _ _
    have hplace : (if x.sm = 0#64 then 180388626432#64 else 8053063680#64) = 8053063680#64 := ite_eq_right (by simpa using hsm)
    have htop : farTop x.sm = 25 := ite_eq_right (by simpa using hsm)
    xcut (.fits 25 { G with base := x.far })
    · exact ⟨⟨rfl, g1, g2, g3⟩, by rw [hsp], by show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14, h15, (by first | rfl | exact hdf), hkept, hdi, hsi, hn0 (by assumption), hargs', hacc', hstk, hdc, (by first | trivial | exact hsize), (by rw [htop]; first | trivial | lia | decide), (by first | trivial | lia | decide)⟩
    · refine hcells 25 (by rw [hlen, htop]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by lia))) _ ?_
      simp only [FarImg.words]
      rw [hfar', hplace]
      rw [hfar', hplace] at hm
      xsep hm
    · lia
  ·
    rename_i hsm _ _ _ _
    have hplace : (if x.sm = 0#64 then 180388626432#64 else 8053063680#64) = 8053063680#64 := ite_eq_right (by simpa using hsm)
    have htop : farTop x.sm = 25 := ite_eq_right (by simpa using hsm)
    xcut (.fits 0 { G with base := x.far })
    · exact ⟨⟨rfl, g1, g2, g3⟩, by rw [hsp], by show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14, h15, (by first | rfl | exact hdf), hkept, hdi, hsi, hn0 (by assumption), hargs', hacc', hstk, hdc, (by first | trivial | exact hsize), (by rw [htop]; first | trivial | lia | decide), (by first | trivial | lia | decide)⟩
    · refine hcells 0 (by rw [hlen, htop]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by lia))) _ ?_
      simp only [FarImg.words]
      rw [hfar', hplace]
      rw [hfar', hplace] at hm
      xsep hm
    · lia
  ·
    rename_i hsm hu
    have hplace : (if x.sm = 0#64 then 180388626432#64 else 8053063680#64) = 180388626432#64 := ite_eq_left hsm
    have htop : farTop x.sm = 28 := ite_eq_left hsm
    have hb : b + 1 ≤ 28 := hbound 28 (by lia) hu
    xcut (.fits (b + 1) { G with base := x.far })
    · exact ⟨⟨rfl, g1, g2, g3⟩, by rw [hsp], by show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14, h15, (by first | rfl | exact hdf), hkept, hdi, hsi, hn0 (by assumption), hargs', hacc', hstk, hdc, (by first | trivial | exact hsize), (by rw [htop]; first | trivial | lia | decide), (by first | trivial | lia | decide)⟩
    · refine hcells (b + 1) (by rw [hlen, htop]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by lia))) _ ?_
      simp only [FarImg.words]
      rw [hfar', hplace]
      rw [hfar', hplace] at hm
      xsep hm
    · lia
  ·
    rename_i hsm _ _ _ _
    have hplace : (if x.sm = 0#64 then 180388626432#64 else 8053063680#64) = 180388626432#64 := ite_eq_left hsm
    have htop : farTop x.sm = 28 := ite_eq_left hsm
    xcut (.fits 28 { G with base := x.far })
    · exact ⟨⟨rfl, g1, g2, g3⟩, by rw [hsp], by show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14, h15, (by first | rfl | exact hdf), hkept, hdi, hsi, hn0 (by assumption), hargs', hacc', hstk, hdc, (by first | trivial | exact hsize), (by rw [htop]; first | trivial | lia | decide), (by first | trivial | lia | decide)⟩
    · refine hcells 28 (by rw [hlen, htop]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by lia))) _ ?_
      simp only [FarImg.words]
      rw [hfar', hplace]
      rw [hfar', hplace] at hm
      xsep hm
    · lia
  ·
    rename_i hsm _ _ _ _
    have hplace : (if x.sm = 0#64 then 180388626432#64 else 8053063680#64) = 180388626432#64 := ite_eq_left hsm
    have htop : farTop x.sm = 28 := ite_eq_left hsm
    xcut (.fits 0 { G with base := x.far })
    · exact ⟨⟨rfl, g1, g2, g3⟩, by rw [hsp], by show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14, h15, (by first | rfl | exact hdf), hkept, hdi, hsi, hn0 (by assumption), hargs', hacc', hstk, hdc, (by first | trivial | exact hsize), (by rw [htop]; first | trivial | lia | decide), (by first | trivial | lia | decide)⟩
    · refine hcells 0 (by rw [hlen, htop]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by lia))) _ ?_
      simp only [FarImg.words]
      rw [hfar', hplace]
      rw [hfar', hplace] at hm
      xsep hm
    · lia

set_option maxHeartbeats 4000000 in
/-- **`fr_parse__fits`**: the mask and the room; from there on the list stands, empty. -/
theorem fr_fitsG {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.FrParse.code k) (room : Room) (dc : Nat) (x : FrArgsG V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (e : Nat) (G : FarImg) :
    (fcuts room dc x R ra t).Region ((frParseG V W room).Outcome (dc + 48) x R ra t) (.fits e G) := by
  xenter hk
  obtain ⟨⟨g0, g1, g2, g3⟩, hsp, hal, h14, h15, hdf, hkept, hdi, hsi, hpos, hargs, hacc0, hstk, hdc, hax, het, he10⟩ := hpre
  obtain ⟨hdi', hsi', hBl, hst, hfree, hfar, hlen⟩ := hargs
  obtain ⟨hrB, hrT, hrP, hrtb, hwtb, hrN, hacc, hwS, hwfar, hNa⟩ := hacc0
  have he28 : e ≤ 28 := Nat.le_trans het (by unfold farTop; split <;> lia)
  have hfits : 2 * 2 ^ e ≤ x.ws.length := by rw [hlen]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) het)
  rw [← h14] at hwS
  have hrS := RdOK.of_wr hwS
  have hp1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hp2 : 2 ^ e ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) he28
  have hmask : BitVec.ofNat 64 (2 ^ e) - 1#64 = BitVec.ofNat 64 (2 ^ e - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  let L : ListS := ⟨⟨BitVec.ofNat 64 (2 ^ e - 1), BitVec.ofNat 64 (2 ^ e) - BitVec.ofNat 64 (2 ^ e - 1) >>> 3, x.far, G.bN, G.bL, G.bE, 0#64, 0#64, 0#64, x.ws.take (2 * 2 ^ e)⟩,
    x.ws.drop (2 * 2 ^ e)⟩
  have hL : ListAt x L e := ⟨he28, he10, hfree, hwfar, hfits, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hoff : 8 * (x.ws.take (2 * 2 ^ e)).length = 16 * 2 ^ e := by rw [List.length_take, Nat.min_eq_left hfits]; lia
  simp only [FrMemG, HeadPart, FarImg.words]
  rw [← h14]
  xrun hk
  ·
    xcut (.split 0 L e)
    · exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hdi, by show s.regs.rdi.toBitVec + s.regs.rsi.toBitVec = _; rw [hdi, hsi], hpos, hBl, hst, hrB, hrT, hrP, hrtb, hwtb, hrN, ⟨hacc, hNa⟩, hstk, hdc⟩, hL, Or.inl rfl, Nat.zero_le _, hdi⟩
    · rw [hax, hmask] at hm
      simp only [FrMemG, ListPart, FarCells, FarImg.words, L]
      rw [← h14, hoff]
      rw [g0, g1, g2, g3] at hm
      xsep hm
    · lia
  ·
    rename_i hlt
    have h65 : 65 ≤ x.a.B.length := by
      rw [hsi] at hlt
      refine Nat.le_of_not_lt fun h => ?_
      have h' : (BitVec.ofNat 64 x.a.B.length).ult 65#64 = true := by
        simp [BitVec.ult, Nat.mod_eq_of_lt hBl]; lia
      rw [h'] at hlt; exact absurd hlt (by decide)
    xcut (.scan (x.a.B.length - 65) L e)
    · refine ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hdi, by show s.regs.rdi.toBitVec + s.regs.rsi.toBitVec = _; rw [hdi, hsi], hpos, hBl, hst, hrB, hrT, hrP, hrtb, hwtb, hrN, ⟨hacc, hNa⟩, hstk, hdc⟩, hL, h65, by lia, ?_, hdi⟩
      rw [hdi, hsi]
      apply BitVec.eq_of_toNat_eq
      simp only [Width.bits, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBl]
      lia
    · rw [hax, hmask] at hm
      simp only [FrMemG, ListPart, FarCells, FarImg.words, L]
      rw [← h14, hoff]
      rw [g0, g1, g2, g3] at hm
      xsep hm
    · lia

end ConLecheX86.F2.Prove.F1.Gap
