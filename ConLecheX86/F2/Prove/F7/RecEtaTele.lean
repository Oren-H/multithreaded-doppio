import ConLecheX86.F2.Prove.F7.CtxCall1
import ConLecheX86.F2.Prove.F7.RecEtaTeleC
import ConLecheX86.F2.Prove.F7.RecEtaTeleM
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F7.RecEtaTele
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.RecEtaTele

/-- `cmpb $7, (%r15,%rax,4)`: the byte the text compares is the header's tag (unit `w`). -/
theorem tag_byte_eq {us : List (BitVec 32)} {w : Nat} {v : NodeE}
    (htag : fld (hdrAt us w) 0 8 = tagOf (.e v)) :
    (BitVec.setWidth 8 (us.getD w 0#32)).toNat = tagOf (.e v) := by
  have h := tag32u us w
  rw [htag] at h
  simp only [BitVec.toNat_setWidth] at h ⊢
  have := (us.getD w 0#32).isLt
  omega

theorem tag_ne7 {us : List (BitVec 32)} {w : Nat} {v : NodeE}
    (htag : fld (hdrAt us w) 0 8 = tagOf (.e v)) (h : (BitVec.setWidth 8 (us.getD w 0#32) == 7#8) = false) :
    ∀ a b, v ≠ .forallE a b := by
  intro a b hab
  subst hab
  have e : BitVec.setWidth 8 (us.getD w 0#32) = 7#8 := BitVec.eq_of_toNat_eq (by rw [tag_byte_eq htag]; rfl)
  rw [e] at h
  exact absurd h (by decide)

theorem tag_eq7 {us : List (BitVec 32)} {w : Nat} {v : NodeE}
    (htag : fld (hdrAt us w) 0 8 = tagOf (.e v)) (h : BitVec.setWidth 8 (us.getD w 0#32) = 7#8) :
    ∃ a b, v = .forallE a b := by
  have h1 := tag_byte_eq htag
  rw [h] at h1
  cases v <;> simp [tagOf] at h1 <;> exact ⟨_, _, rfl⟩

/-- A child read as a unit (`movl c(%r15,%rbp,4)`), at the index the stepper leaves. -/
theorem ldu {us : List (BitVec 32)} {i w c a : Nat} (hi : i = w) (hu : us.getD (w + c) 0 = BitVec.ofNat 32 a)
    (ha : a < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (i + c) 0#32)).toNat = a := by
  subst hi; exact unit_val hu ha

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- The contract restricted to counts at most `b` (the recursion's measure). -/
def recEtaTeleCb (r b : Nat) : Contract (KArgs V TeleA) :=
  rmC V { regs := fun σ x t => TeleA.regs σ x t ∧ x.n ≤ b, res := resOH }
    (fun x fe e => recEtaTeleHF2 e (K fe r e) fe x.n x.d x.f x.T) r

/-- The arguments of a callee: the caller's `S`, `B`, `fe`, tower, stack area; a new image, state, fuel, own part. -/
def re {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

inductive Cut | entry

def cuts (r b : Nat) (x : KArgs V TeleA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "rec_eta_tele"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (recEtaTeleCb V K r b).args x s ∧
        (recEtaTeleCb V K r b).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ConLecheX86.F2.Prove.F7.KCells V x.S x.B x.x ∗
          ConLecheX86.Prove.F7.KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- A return of the body: the frame's cells back into the stack area, the return cell into a region. -/
theorem ret_out {r b : Nat} {x : KArgs V TeleA} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Option Handle) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hsp : s.regs.rsp = t.regs.rsp) (h56 : x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : recEtaTeleHF2 x.e (K x.fe r x.e) x.fe x.a.n x.a.d x.a.f x.a.T x.σ = .ok (v, σ') ∧
      resOH v σ' st.noMem ∧ KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ memRegion s.regs.rsp.toBitVec 8 ∗ ((ConLecheX86.F2.Prove.F7.KCells V x.S x.B x' ∗ ConLecheX86.Prove.F7.KnotWords x.S x.lim φ' x.e ∗ emp ∗
      (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 56#64).toNat - x.lo.toNat))) ∗ R)) :
    (recEtaTeleCb V K r b).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept hres ?_
  rw [← hsp, ConLecheX86.Prove.F7.RecEtaTele.frame_split h56]
  exact Satisfies.mono hP hm

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (r b : Nat) (hK : KnotMeets V K r) (nd : Nat)
    (hnd : nd ≤ 65536)
    (hfree : CtxFree V)
    (hSt : ∀ (fe : EnvV) (e : Bool) (n d : Nat) (f T : Handle), ConLecheX86.Prove.F11.Strict.St d (recEtaTeleHF2 e (K fe r e) fe n d f T))
    (hF : (ctxOpenC V nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hIn : (inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hA : (mkAppK V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hAb : (ctxCloseC V nd).Meets 0 (Kraken.Labels.label! "ctx_close"))
    (hL : (mkLamK V nd).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hI : (iotaRecAtC V K r).Meets 0 (Kraken.Labels.label! "iota_rec_at"))
    (ih : ∀ b', b' < b → (recEtaTeleCb V K r b').Meets 0 (Kraken.Labels.label! "rec_eta_tele"))
    (x : KArgs V TeleA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K r b x R ra t).Region ((recEtaTeleCb V K r b).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hregs, hnb⟩, hrep, hφn, hφt, hlo, hneed⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hS := hsA.state
  simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
  rw [← h14, ← h15, ← hsp]
  rw [← h14] at hS
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept (ConLecheX86.Prove.F7.RecEtaTele.to_any2 hm)
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h56 : x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by
      have : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl; omega
    have hfr : StackAt 56 s.regs.rsp.toBitVec := harea.guard h56
    obtain ⟨hfrR, hfrW⟩ := hfr
    rw [ConLecheX86.Prove.F7.RecEtaTele.frame_split h56]
    have h64 : 64 ≤ s.regs.rsp.toBitVec.toNat := by have : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl; omega
    obtain ⟨hdi, hsi, hdx, hcx, hlf, hlT⟩ := hregs
    have hT32 : x.a.T < 2 ^ 32 := hlT.lt32 hrep.1.wf
    have hf32 : x.a.f < 2 ^ 32 := hlf.lt32 hrep.1.wf
    xrun hk
    ·
      rename_i _ hn0
      rw [h14, h15]
      refine ConLecheX86.F2.Prove.F7.wpS_callK V (by xtgt) hK.whnf (re V x x.x x.σ x.φ (⟨x.a.T, x.a.d⟩ : HD)) ?_ h14 h15 ?_ hrep hφn hφt
        hlo ?_ ⟨hsA, htA, heA, hhA, hkA⟩ trivial ?_ ?_ hdf ?_ ?_
        (F := ConLecheX86.Prove.F7.RecEtaTele.Fr s.regs.rsp.toBitVec ra.toBitVec s.regs.r13.toBitVec s.regs.r12.toBitVec s.regs.rbp.toBitVec
          s.regs.rbx.toBitVec (memRegion (s.regs.rsp.toBitVec - 40#64) 8) (memRegion (s.regs.rsp.toBitVec - 48#64) 8)
          (memRegion (s.regs.rsp.toBitVec - 56#64) 8) R)
      · simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, re, ConLecheX86.Prove.F7.RecEtaTele.Fr]
        xent
      · refine ⟨?_, ?_, hlT⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.a.T
          exact ConLecheX86.Prove.F7.RecEtaTele.zext32 hsi hT32
        · exact hcx
      · show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat
        rw [ConLecheX86.Prove.F7.RecEtaTele.sub56_nat _ (by omega)]; have : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl; omega
      · show StackArea x.lo (s.regs.rsp.toBitVec - 56#64 - 8#64)
        rw [ConLecheX86.Prove.F7.RecEtaTele.sub56_8 _ h64]; exact harea.below (by have : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl; omega)
      · exact ConLecheX86.Prove.F7.RecEtaTele.sub56_al _ (by omega) hal
      · intro s' w σ1 x1 φ1 hm1 hres1 hrep1 hgeom1 hext1 hφ1 hext1_pk
        simp only [re] at hm1 hrep1 hgeom1 hext1 hφ1 hext1_pk
        have hax1 : s'.regs.rax.toBitVec.toNat = w := hres1.1
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hres1.2
        have hok1 := hrep1.1
        obtain ⟨htag1, hfl1, hw1, hw2, hw32⟩ := live_facts2 hok1 hv
        have hacc00 : KAcc V x.S x.B x.x := ⟨hsA, htA, heA, hhA, hkA⟩
        have hsA1 : StoreAcc2 x.B x.S x1.img := (hacc00.of_geom hgeom1).1
        have hB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
          rw [h15]; exact hsA1.2.1
        have hup1 := Node.units_pos (Node.e v)
        have hax1' : s'.regs.rax.toBitVec.toNat < x1.img.us.length := by omega
        simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, re, ConLecheX86.Prove.F7.RecEtaTele.Fr, StoreCells2]
        rw [← h14, ← h15]
        obtain ⟨n', hn'⟩ : ∃ n', x.a.n = n' + 1 := ⟨x.a.n - 1, by
          have : x.a.n ≠ 0 := by
            intro h0
            have e : s.regs.rdx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hdx, h0]; rfl)
            rw [e] at hn0; exact absurd hn0 (by decide)
          omega⟩
        xrun hk
        ·
          rename_i h7
          rw [hax1] at h7
          obtain ⟨dom, body, rfl⟩ := tag_eq7 htag1 h7
          obtain ⟨hpd, hpb⟩ : x1.img.us.getD (w + 1) 0 = BitVec.ofNat 32 dom ∧
              x1.img.us.getD (w + 2) 0 = BitVec.ofNat 32 body := hfl1
          obtain ⟨hdw, hbw, hld, hlb⟩ := ConLecheX86.Prove.F7.RecEtaTele.forall_kids2 hok1.wf hv
          have hbp : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = w := zx32 hax1 hw32
          have hu3 : (Node.e (.forallE dom body)).units = 3 := units_small rfl
          have hw1' : w + 2 < x1.img.us.length := by have := hw2; simp only [Handle] at this ⊢; omega
          have hacc0 : KAcc V x.S x.B x.x := ⟨hsA, htA, heA, hhA, hkA⟩
          have hneedM : x.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat := by
            rw [ConLecheX86.Prove.F7.RecEtaTele.sub56_nat _ (by omega)]; have : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl; omega
          have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
            rw [ConLecheX86.Prove.F7.RecEtaTele.sub56_8 _ h64]; exact harea.below (by have : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl; omega)
          have halC := ConLecheX86.Prove.F7.RecEtaTele.sub56_al _ (by omega) hal
          xrun hk
          refine wpS_ctxOpen V hfree (F := ?F1) (by xtgt) hF (re V x x1 σ1 φ1 (⟨x.a.d, dom, true⟩ : OA)) (NestAt.nil σ1 x.a.d) rfl
            ⟨fun _ => rfl, fun _ => rfl⟩ ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hacc ?harea ?hal ?hdf ?hret ?hend
          case hmem =>
            simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
            rw [← h14, ← h15]
            xent
          case h14 => exact h14
          case h15 => exact h15
          case hregs => exact ⟨hcx, ldu hbp hpd (Nat.lt_trans hdw hw32), ⟨fun _ => rfl, fun _ => rfl⟩, hld⟩
          case hrep => exact hrep1
          case htop => exact Nat.le_trans hφ1 hφt
          case hlo => exact hlo
          case hneed => exact hneedM
          case hacc => exact hacc0.of_geom hgeom1
          case harea => exact hareaC
          case hal => exact halC
          case hdf => rfl
          case hend =>
            intro ra' a' s'' hg hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
              (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
          case hret =>
            intro s2 fv _ σ2 x2 φ2 _ hm2 h29 hfv2 hlfv _ hN2 _ hrep2 hgeom2 hext2 hφ2 hext2_pk
            simp only [re] at hm2 h29 hrep2 hgeom2 hext2 hφ2 hext2_pk
            have hd32 : x.a.d < 2 ^ 32 := Nat.lt_trans h29 (by decide)
            have hv2 : σ2.store.viewE? w = some (.forallE dom body) := hext2.viewE? hv
            obtain ⟨-, hfl2, -, hw2', -⟩ := live_facts2 hrep2.1 hv2
            obtain ⟨-, hpb2⟩ : x2.img.us.getD (w + 1) 0 = BitVec.ofNat 32 dom ∧
                x2.img.us.getD (w + 2) 0 = BitVec.ofNat 32 body := hfl2
            have hG2 : KGeom V x.x x2 := hgeom1.trans hgeom2
            have hX2 : x.σ.store.Ext (σ2.store.withCtx x.σ.store.ctx) := ext_in (ext_self hext1) hext2
            have hX2_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ2.store.withCtx x.σ.store.ctx) x.x.img x2.img := pads_in (ext_self hext1) hext2 (pads_self hext1_pk) hext2_pk
            have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hφ1
            have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
              rw [h15]; exact (hacc0.of_geom hG2).1.2.1
            have hw2'' : w + 2 < x2.img.us.length := by have := hw2'; simp only [Handle] at this ⊢; omega
            have hfv32 : fv < 2 ^ 32 := hlfv.lt32 hrep2.1.wf
            simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
            rw [← h14, ← h15]
            xrun hk
            xcallK2 hIn with (re V x x2 σ2 φ2 (⟨body, fv, 0⟩ : HHN)) (frame := F2)
            case hmem =>
              simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
              rw [← h14, ← h15]
              xent
            case hregs =>
              exact ⟨ldu hbp hpb2 (Nat.lt_trans hbw hw32), zx32 hfv2 hfv32, rfl,
                (live_in hlb hext2), hlfv⟩
            case h14 => exact h14
            case h15 => exact h15
            case hrep => exact hrep2
            case hn => exact Nat.le_trans hΦ2 hφt
            case htop => exact Nat.le_trans hΦ2 hφt
            case hlo => exact hlo
            case hneed => exact hneedM
            case hacc => exact hacc0.of_geom hG2
            case hxacc => trivial
            case harea => exact hareaC
            case hal => exact halC
            case hdf => rfl
            case hend =>
              intro ra' a' s'' hg hm'
              exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
            case hret =>
              intro s3 b' σ3 x3 φ3 hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
              simp only [re] at hm3 hrep3 hgeom3 hext3 hφ3 hext3_pk
              have hb3 : s3.regs.rax.toBitVec.toNat = b' := hres3.1
              have hlb3 : LiveE σ3.store b' := hres3.2
              have hG3 : KGeom V x.x x3 := hG2.trans hgeom3
              have hX3 : x.σ.store.Ext (σ3.store.withCtx x.σ.store.ctx) := ext_put hX2 hext3
              have hX3_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ3.store.withCtx x.σ.store.ctx) x.x.img x3.img := pads_put hX2 hext3 hX2_pk hext3_pk
              have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
              have hb32 : b' < 2 ^ 32 := hlb3.lt32 hrep3.1.wf
              simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
              rw [← h14, ← h15]
              xrun hk
              xcallK2 hA with (re V x x3 σ3 φ3 (⟨x.a.f, fv⟩ : HH)) (frame := F3)
              case hmem =>
                simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
                rw [← h14, ← h15]
                xent
              case hregs => exact ⟨zx32 hdi hf32, zx32 hfv2 hfv32, (live_in hlf hX3), hlfv.ext hext3⟩
              case h14 => exact h14
              case h15 => exact h15
              case hrep => exact hrep3
              case hn => exact Nat.le_trans hΦ3 hφt
              case htop => exact Nat.le_trans hΦ3 hφt
              case hlo => exact hlo
              case hneed => exact hneedM
              case hacc => exact hacc0.of_geom hG3
              case hxacc => trivial
              case harea => exact hareaC
              case hal => exact halC
              case hdf => rfl
              case hend =>
                intro ra' a' s'' hg hm'
                exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                  (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
              case hret =>
                intro s4 f' σ4 x4 φ4 hm4 hres4 hrep4 hgeom4 hext4 hφ4 hext4_pk
                simp only [re] at hm4 hrep4 hgeom4 hext4 hφ4 hext4_pk
                have hf4 : s4.regs.rax.toBitVec.toNat = f' := hres4.1
                have hlf4 : LiveE σ4.store f' := hres4.2
                have hG4 : KGeom V x.x x4 := hG3.trans hgeom4
                have hX4 : x.σ.store.Ext (σ4.store.withCtx x.σ.store.ctx) := ext_put hX3 hext4
                have hX4_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ4.store.withCtx x.σ.store.ctx) x.x.img x4.img := pads_put hX3 hext4 hX3_pk hext4_pk
                have hΦ4 : φ4 ≤ x.φ := Nat.le_trans hφ4 hΦ3
                have hf'32 : f' < 2 ^ 32 := hlf4.lt32 hrep4.1.wf
                simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
                rw [← h14, ← h15]
                xrun hk
                have hb1 : 1 ≤ b := by omega
                have hrdx : (s.regs.rdx.toBitVec - 1#64).toNat = n' := by
                  have := s.regs.rdx.toBitVec.isLt
                  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
                have hrcx : (s.regs.rcx.toBitVec + 1#64).toNat = x.a.d + 1 := by
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hneed0 : x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat := by omega
                xcallK2 (ih (b - 1) (by omega)) with (re V x x4 σ4 φ4 (⟨f', b', n', x.a.d + 1⟩ : TeleA)) (frame := F4)
                case hmem =>
                  simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
                  rw [← h14, ← h15]
                  xent
                case hregs =>
                  exact ⟨⟨zx32 hf4 hf'32, zx32 hb3 hb32, hrdx, hrcx, hlf4, hlb3.ext hext4⟩, show n' ≤ b - 1 by omega⟩
                case h14 => exact h14
                case h15 => exact h15
                case hrep => exact hrep4
                case hn => exact Nat.le_trans hΦ4 hφn
                case htop => exact Nat.le_trans hΦ4 hφt
                case hlo => exact hlo
                case hneed => exact hneed0
                case hacc => exact hacc0.of_geom hG4
                case hxacc => trivial
                case harea => exact hareaC
                case hal => exact halC
                case hdf => rfl
                case hend =>
                  intro ra' a' s'' hg hm'
                  exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                    (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
                case hret =>
                  intro s5 o σ5 x5 φ5 hm5 hres5 hrep5 hgeom5 hext5 hφ5 hext5_pk
                  simp only [re] at hm5 hrep5 hgeom5 hext5 hφ5 hext5_pk
                  have hG5 : KGeom V x.x x5 := hG4.trans hgeom5
                  have hX5 : x.σ.store.Ext (σ5.store.withCtx x.σ.store.ctx) := ext_put hX4 hext5
                  have hX5_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ5.store.withCtx x.σ.store.ctx) x.x.img x5.img := pads_put hX4 hext5 hX4_pk hext5_pk
                  have hΦ5 : φ5 ≤ x.φ := Nat.le_trans hφ5 hΦ4
                  simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
                  rw [← h14, ← h15]
                  cases o with
                  | none =>
                    have h0 : s5.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres5
                    xrun hk
                    xend
                    refine ret_out V K none (putCtx σ5 x.σ.store.ctx) x5 φ5 hsp h56 rfl rfl hsaved hkept
                      ⟨by rw [hn', ← hext1.ctx]; exact m_succ_none hm1 hv hm2 hm3 hm4 hm5, hres5,
                        hfree.rep _ hrep5, hG5, hX5, hΦ5, hX5_pk⟩ hm ?_
                    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
                    rw [← h14, ← h15]
                    xent
                  | some a =>
                    have ha5 : s5.regs.rax.toBitVec.toNat = a := hres5.1
                    have hla5 : LiveE σ5.store a := hres5.2
                    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla5
                    have ha1 : 1 ≤ a := Nat.le_trans (by decide : 1 ≤ 2) (live_facts2 hrep5.1 hva).2.2.1
                    have ha32 : a < 2 ^ 32 := hla5.lt32 hrep5.1.wf
                    have h0 : (s5.regs.rax.toBitVec == 0#64) = false := by
                      simp only [beq_eq_false_iff_ne, ne_eq]
                      intro h
                      have e : a = 0 := by rw [← ha5, h]; rfl
                      rw [e] at ha1; exact absurd ha1 (by decide)
                    xrun hk
                    xcallKF2 (show (ctxCloseK V clF2 nd).Meets 0 (Kraken.Labels.label! "ctx_close") from hAb) with (re V x x5 σ5 φ5 (⟨a, x.a.d, [fv]⟩ : CA)) (frame := F5)
                    case hmem =>
                      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
                      rw [← h14, ← h15]
                      xent
                    case hregs => exact ⟨zx32 ha5 ha32, hcx, rfl, hla5⟩
                    case hxi => trivial
                    case hxf =>
                      have h25 := (kept_inst1 hm3 (hfree.strict hrep2) (x.a.d + 1)).trans ((kept_app hm4 (hfree.strict hrep3) (x.a.d + 1)).trans
                        ((hSt x.fe x.e n' (x.a.d + 1) f' b').kept (hfree.strict hrep4) hm5))
                      exact hN2.keep h25 (Nat.le_refl _) fun g v hg => (hext3.trans (hext4.trans hext5)).viewE? hg
                    case h14 => exact h14
                    case h15 => exact h15
                    case hrep => exact hrep5
                    case hn => exact Nat.le_trans hΦ5 hφt
                    case htop => exact Nat.le_trans hΦ5 hφt
                    case hlo => exact hlo
                    case hneed => exact hneedM
                    case hacc => exact hacc0.of_geom hG5
                    case hxacc => trivial
                    case harea => exact hareaC
                    case hal => exact halC
                    case hdf => rfl
                    case hend =>
                      intro ra' a' s'' hg hm'
                      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                        (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
                    case hret =>
                      intro s6 eA σ6 x6 φ6 hm6 hres6 hrep6 hgeom6 hext6 hφ6 hext6_pk
                      simp only [re] at hm6 hrep6 hgeom6 hext6 hφ6 hext6_pk
                      have he6 : s6.regs.rax.toBitVec.toNat = eA := hres6.1
                      have hle6 : LiveE σ6.store eA := hres6.2
                      have heA32 : eA < 2 ^ 32 := hle6.lt32 hrep6.1.wf
                      have hG6 : KGeom V x.x x6 := hG5.trans hgeom6
                      have hX6 : x.σ.store.Ext (σ6.store.withCtx x.σ.store.ctx) := ext_put hX5 hext6
                      have hX6_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ6.store.withCtx x.σ.store.ctx) x.x.img x6.img := pads_put hX5 hext6 hX5_pk hext6_pk
                      have hΦ6 : φ6 ≤ x.φ := Nat.le_trans hφ6 hΦ5
                      have hX16 : σ1.store.Ext (σ6.store.withCtx σ1.store.ctx) := ext_put hext2 (hext3.trans (hext4.trans (hext5.trans hext6)))
                      have hv6 : σ6.store.viewE? w = some (.forallE dom body) := hX16.viewE? hv
                      obtain ⟨-, hfl6, -, hw6', -⟩ := live_facts2 hrep6.1 hv6
                      obtain ⟨hpd6, -⟩ : x6.img.us.getD (w + 1) 0 = BitVec.ofNat 32 dom ∧
                          x6.img.us.getD (w + 2) 0 = BitVec.ofNat 32 body := hfl6
                      have hB6 : RdOK s.regs.r15.toBitVec (4 * x6.img.us.length) := by
                        rw [h15]; exact (hacc0.of_geom hG6).1.2.1
                      have hw6'' : w + 2 < x6.img.us.length := by
                        have := hw6'; simp only [Handle] at this ⊢; omega
                      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
                      rw [← h14, ← h15]
                      xrun hk
                      xcallK2 hL with (re V x x6 σ6 φ6 (⟨dom, eA⟩ : HH)) (frame := F6)
                      case hmem =>
                        simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
                        rw [← h14, ← h15]
                        xent
                      case hregs =>
                        exact ⟨ldu hbp hpd6 (Nat.lt_trans hdw hw32), zx32 he6 heA32,
                          (live_in hld hX16), hle6⟩
                      case h14 => exact h14
                      case h15 => exact h15
                      case hrep => exact hrep6
                      case hn => exact Nat.le_trans hΦ6 hφt
                      case htop => exact Nat.le_trans hΦ6 hφt
                      case hlo => exact hlo
                      case hneed => exact hneedM
                      case hacc => exact hacc0.of_geom hG6
                      case hxacc => trivial
                      case harea => exact hareaC
                      case hal => exact halC
                      case hdf => rfl
                      case hend =>
                        intro ra' a' s'' hg hm'
                        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                          (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
                      case hret =>
                        intro s7 lam σ7 x7 φ7 hm7 hres7 hrep7 hgeom7 hext7 hφ7 hext7_pk
                        simp only [re] at hm7 hrep7 hgeom7 hext7 hφ7 hext7_pk
                        have hG7 : KGeom V x.x x7 := hG6.trans hgeom7
                        have hX7 : x.σ.store.Ext (σ7.store.withCtx x.σ.store.ctx) := ext_put hX6 hext7
                        have hX7_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ7.store.withCtx x.σ.store.ctx) x.x.img x7.img := pads_put hX6 hext7 hX6_pk hext7_pk
                        have hΦ7 : φ7 ≤ x.φ := Nat.le_trans hφ7 hΦ6
                        simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
                        rw [← h14, ← h15]
                        xrun hk
                        xend
                        refine ret_out V K (some lam) (putCtx σ7 x.σ.store.ctx) x7 φ7 hsp h56 rfl rfl hsaved hkept
                          ⟨by rw [hn', ← hext1.ctx]; exact m_succ_some hm1 hv hm2 hm3 hm4 hm5 hm6 hm7, hres7,
                            hfree.rep _ hrep7, hG7, hX7, hΦ7, hX7_pk⟩ hm ?_
                        simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
                        rw [← h14, ← h15]
                        xent
        ·
          rename_i h7 _
          rw [hax1] at h7
          have hne := tag_ne7 htag1 h7
          xend
          refine ret_out V K none σ1 x1 φ1 hsp h56 rfl rfl hsaved hkept
            ⟨by rw [hn']; exact m_succ_other hm1 hv hne, rfl, hrep1, hgeom1, hext1, hφ1, hext1_pk⟩ hm ?_
          simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
          rw [← h14, ← h15]
          xent
      · intro ra' a' s' hg hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (ConLecheX86.Prove.F7.RecEtaTele.to_any2 hm')))
    ·
      rename_i _ hz
      have hn0' : x.a.n = 0 := by rw [← hdx, hz]; rfl
      have hacc0 : KAcc V x.S x.B x.x := ⟨hsA, htA, heA, hhA, hkA⟩
      have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
        rw [ConLecheX86.Prove.F7.RecEtaTele.sub56_8 _ h64]; exact harea.below (by have : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl; omega)
      have halC := ConLecheX86.Prove.F7.RecEtaTele.sub56_al _ (by omega) hal
      have hneed0 : x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat := by
        rw [ConLecheX86.Prove.F7.RecEtaTele.sub56_nat _ (by omega)]; have : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl; omega
      rw [h14, h15]
      xcallK2 hI with (re V x x.x x.σ x.φ (⟨x.a.f, x.a.d⟩ : HD)) (frame := G1)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, re]
        xent
      case hregs => exact ⟨zx32 hdi hf32, hcx, hlf⟩
      case h14 => exact h14
      case h15 => exact h15
      case hrep => exact hrep
      case hn => exact hφn
      case htop => exact Nat.le_trans (Nat.le_refl _) hφt
      case hlo => exact hlo
      case hneed => exact hneed0
      case hacc => exact hacc0.of_geom (ConLecheX86.F2.Prove.F7.KGeom.refl x.x)
      case hxacc => trivial
      case harea => exact hareaC
      case hal => exact halC
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s'' hg hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
          (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
      case hret =>
        intro s1 o σ1 x1 φ1 hm1 hres1 hrep1 hgeom1 hext1 hφ1 hext1_pk
        simp only [re] at hm1 hrep1 hgeom1 hext1 hφ1 hext1_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
        rw [← h14, ← h15]
        cases o with
        | none =>
          have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres1
          xrun hk
          xend
          refine ret_out V K none σ1 x1 φ1 hsp h56 rfl rfl hsaved hkept
            ⟨by rw [hn0']; exact m_zero_none hm1, hres1, hrep1, hgeom1, hext1, hφ1, hext1_pk⟩ hm ?_
          simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
          rw [← h14, ← h15]
          xent
        | some a =>
          have ha1' : s1.regs.rax.toBitVec.toNat = a := hres1.1
          have hla1 : LiveE σ1.store a := hres1.2
          obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla1
          have ha1 : 1 ≤ a := Nat.le_trans (by decide : 1 ≤ 2) (live_facts2 hrep1.1 hva).2.2.1
          have ha32 : a < 2 ^ 32 := hla1.lt32 hrep1.1.wf
          have h0 : (s1.regs.rax.toBitVec == 0#64) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro h
            have e : a = 0 := by rw [← ha1', h]; rfl
            rw [e] at ha1; exact absurd ha1 (by decide)
          xrun hk
          xcallK2 hK.infer with (re V x x1 σ1 φ1 (⟨a, false, x.a.d⟩ : HFD)) (frame := G2)
          case hmem =>
            simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
            rw [← h14, ← h15]
            xent
          case hregs => exact ⟨zx32 ha1' ha32, rfl, hcx, hla1⟩
          case h14 => exact h14
          case h15 => exact h15
          case hrep => exact hrep1
          case hn => exact (Nat.le_trans hφ1 hφn)
          case htop => exact Nat.le_trans hφ1 hφt
          case hlo => exact hlo
          case hneed => exact hneed0
          case hacc => exact hacc0.of_geom hgeom1
          case hxacc => trivial
          case harea => exact hareaC
          case hal => exact halC
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s'' hg hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
              (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
          case hret =>
            intro s2 te σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
            simp only [re, Bool.false_eq_true, ↓reduceIte] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
            have hte : s2.regs.rax.toBitVec.toNat = te := hres2.1
            have hlte : LiveE σ2.store te := hres2.2
            have hte32 : te < 2 ^ 32 := hlte.lt32 hrep2.1.wf
            have hG2 : KGeom V x.x x2 := hgeom1.trans hgeom2
            have hX2 : x.σ.store.Ext σ2.store := hext1.trans hext2
            have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
            have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hφ1
            simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
            rw [← h14, ← h15]
            xrun hk
            xcallK2 hK.defeq with (re V x x2 σ2 φ2 (⟨te, x.a.T, x.a.d⟩ : HHD)) (frame := G3)
            case hmem =>
              simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
              rw [← h14, ← h15]
              xent
            case hregs => exact ⟨zx32 hte hte32, zx32 hsi hT32, hcx, hlte, hlT.ext hX2⟩
            case h14 => exact h14
            case h15 => exact h15
            case hrep => exact hrep2
            case hn => exact (Nat.le_trans hΦ2 hφn)
            case htop => exact Nat.le_trans hΦ2 hφt
            case hlo => exact hlo
            case hneed => exact hneed0
            case hacc => exact hacc0.of_geom hG2
            case hxacc => trivial
            case harea => exact hareaC
            case hal => exact halC
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s'' hg hm'
              exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
            case hret =>
              intro s3 bb σ3 x3 φ3 hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
              simp only [re] at hm3 hrep3 hgeom3 hext3 hφ3 hext3_pk
              have hG3 : KGeom V x.x x3 := hG2.trans hgeom3
              have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
              have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
              have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
              simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2, re]
              rw [← h14, ← h15]
              xrun hk
              · rename_i hbz _
                have hbf : bb = false := resB_false hres3 hbz
                subst hbf
                xend
                refine ret_out V K none σ3 x3 φ3 hsp h56 rfl rfl hsaved hkept
                  ⟨by rw [hn0']; exact m_zero_some hm1 hm2 hm3, rfl, hrep3, hG3, hX3, hΦ3, hX3_pk⟩ hm ?_
                simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
                rw [← h14, ← h15]
                xent
              · rename_i _ hbz
                have hbt : bb = true := resB_true hres3 hbz
                subst hbt
                xend
                refine ret_out V K (some a) σ3 x3 φ3 hsp h56 rfl rfl hsaved hkept
                  ⟨by rw [hn0']; exact m_zero_some hm1 hm2 hm3, ⟨zx32 ha1' ha32, hla1.ext (hext2.trans hext3)⟩,
                    hrep3, hG3, hX3, hΦ3, hX3_pk⟩ hm ?_
                simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
                rw [← h14, ← h15]
                xent

/-- The contract at every bound `b` (strong induction on `b`: the recursive call is at `b - 1`). -/
theorem meets_b {k : Nat} (hk : XInfixAt code k) (r : Nat) (hK : KnotMeets V K r) (nd : Nat) (hnd : nd ≤ 65536)
    (hfree : CtxFree V)
    (hSt : ∀ (fe : EnvV) (e : Bool) (n d : Nat) (f T : Handle), ConLecheX86.Prove.F11.Strict.St d (recEtaTeleHF2 e (K fe r e) fe n d f T))
    (hF : (ctxOpenC V nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hIn : (inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hA : (mkAppK V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hAb : (ctxCloseC V nd).Meets 0 (Kraken.Labels.label! "ctx_close"))
    (hL : (mkLamK V nd).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hI : (iotaRecAtC V K r).Meets 0 (Kraken.Labels.label! "iota_rec_at")) :
    ∀ b, (recEtaTeleCb V K r b).Meets 0 (Kraken.Labels.label! "rec_eta_tele") := by
  intro b
  refine Nat.strongRecOn (motive := fun b => (recEtaTeleCb V K r b).Meets 0 (Kraken.Labels.label! "rec_eta_tele"))
    b ?_
  intro b ih
  · intro x R ra t hcall hargs hacc _
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V K r b x R ra t).runs_label
      (fun | .entry => r_entry V K hk r b hK nd hnd hfree hSt hF hIn hA hAb hL hI ih x R ra t) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- The contract without the bound: the bound `b = n` of the call itself. -/
theorem meets_code {k : Nat} (hk : XInfixAt code k) (r : Nat) (hK : KnotMeets V K r) (nd : Nat) (hnd : nd ≤ 65536)
    (hfree : CtxFree V)
    (hSt : ∀ (fe : EnvV) (e : Bool) (n d : Nat) (f T : Handle), ConLecheX86.Prove.F11.Strict.St d (recEtaTeleHF2 e (K fe r e) fe n d f T))
    (hF : (ctxOpenC V nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hIn : (inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hA : (mkAppK V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hAb : (ctxCloseC V nd).Meets 0 (Kraken.Labels.label! "ctx_close"))
    (hL : (mkLamK V nd).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hI : (iotaRecAtC V K r).Meets 0 (Kraken.Labels.label! "iota_rec_at")) :
    (recEtaTeleC V K r).Meets 0 (Kraken.Labels.label! "rec_eta_tele") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, hregs, hrest⟩ := hargs
  exact meets_b V K hk r hK nd hnd hfree hSt hF hIn hA hAb hL hI x.a.n x R ra t hcall
    ⟨h14, h15, ⟨hregs, Nat.le_refl _⟩, hrest⟩ hacc hstk

end ConLecheX86.F2.Prove.F7.RecEtaTele
