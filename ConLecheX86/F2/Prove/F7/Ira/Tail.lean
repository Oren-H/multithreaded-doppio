import ConLecheX86.F2.Prove.F7.Ira.Code
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Ira.Tail
open_if_ns ConLecheX86.Prove

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Ira.Code
open ConLecheX86.Prove.F7.IotaB (hs BufCells BufAcc BufOK IsName)
open ConLecheX86.Prove.F7.WhnfCore (bufSz)

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem bufSz_mod (k : Nat) : WhnfCore.bufSz k % 16 = 0 := by
  unfold WhnfCore.bufSz; lia

omit [XHost] in
theorem bufSz_le (k : Nat) : 4 * k ≤ WhnfCore.bufSz k := by
  unfold WhnfCore.bufSz; lia

omit [XHost] in
theorem bufSz_lt {k : Nat} (h : k < 2 ^ 32) : WhnfCore.bufSz k < 2 ^ 35 := by
  have hd : WhnfCore.bufSz k ≤ 4 * k + 15 := by
    unfold WhnfCore.bufSz; exact Nat.div_mul_le_self _ _
  lia

omit [XHost] in
theorem lit_toNat {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **A 32-bit load at unit `j` of the arena's units**: the unit itself. -/
theorem memRd_u32U {P F : SepProp} {a ea : BitVec 64} {us : List (BitVec 32)} {j : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hk : ea = a + BitVec.ofNat 64 (4 * j)) (hj : j < us.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (us.getD j 0#32) := by
  subst hk
  have hr := ConLecheX86.Prove.Store.MemRd.of_words32_unit_lowU (w := .W32) h (by decide) hj
  have e : (us.getD j 0#32).setWidth (Width.W32).bits = us.getD j 0#32 := BitVec.setWidth_eq _
  rw [e] at hr
  exact hr

theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (SepProp.Satisfies P) a w v)
    (k : MemRd (SepProp.Satisfies P) a w v → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies P) := k hr

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem any_frame {A R : SepProp} {m : DataMem} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- A give-up memory reshaped to the frame the caller names. -/
theorem any_drop {F R X : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) :
    m ⊨ anyHeap ∗ R :=
  any_absorb (SepProp.Satisfies.mono (sepConj_mono_right (SepProp.entails_trans h
    (X86WP.Heap.Entails.of_eq (sepConj_comm R X)))) hm)

omit [XHost] in
/-- **The buffer's words are the handles they came from**: `spine_fill` writes each argument as a u32, and every
argument of a live spine is below `2 ^ 32`, so reading the buffer back through `hs` gives the list again. -/
theorem hs_map_ofNat : ∀ (l : List Handle), (∀ a ∈ l, a < 2 ^ 32) →
    hs (List.map (BitVec.ofNat 32) l) = l
  | [], _ => rfl
  | a :: t, h => by
    have ha : a < 2 ^ 32 := h a (by simp)
    have ht : hs (List.map (BitVec.ofNat 32) t) = t :=
      hs_map_ofNat t (fun b hb => h b (by simp [hb]))
    simp only [hs, List.map_cons] at ht ⊢
    rw [ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

omit [XHost] in
/-- The arguments of a live spine: as many as `numArgsS` counts, each live. -/
theorem args_facts {st : Store} (hwf : st.WF) : ∀ (h : Handle) {acc args : List Handle} {k : Nat},
    Red.appArgsAccS st h acc = some args → Red.numArgsS st h 0 = some k →
    args.length = acc.length + k ∧ ∀ a ∈ args, a ∈ acc ∨ LiveE st a := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc args k ha hk
    rcases ConLecheX86.Prove.F5.Spine.numArgsS_cases hk with ⟨v, hv, hna, rfl⟩ | ⟨f, a, hv, hf, h1, hk'⟩
    · rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna] at ha
      cases ha
      exact ⟨rfl, fun a ha => Or.inl ha⟩
    · rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf] at ha
      obtain ⟨hl, hm⟩ := ih f hf ha hk'
      obtain ⟨-, -, -, hla⟩ := ConLecheX86.Prove.F5.Spine.app_kids hwf hv
      refine ⟨by rw [hl]; simp only [List.length_cons]; lia, ?_⟩
      intro b hb
      rcases hm b hb with hb' | hb'
      · rcases List.mem_cons.mp hb' with rfl | hb''
        · exact Or.inr hla
        · exact Or.inl hb''
      · exact Or.inr hb'

set_option maxHeartbeats 16000000 in
/-- **The block `iota_rec_at__room`**: the room test against the stack limit, the argument buffer carved from the
stack area, `spine_fill` into it, and the recursive `iota_rec` on the recursor's CREC, then the jump to the
function's epilogue.

At the entry of the block `rsp` is the frame pointer `bp` (the carve has not happened), `rcx` holds the buffer's
size as `b0` computed it (`bufSz na`, the `leaq 15(,%r12,4)` and `andq $-16` of `b0`) and `rax` holds
`bp - S_LIMIT` as `b0`'s `subq 56(%r14), %rax` left it, without a borrow. The three frame words at `bp`, `bp + 8`
and `bp + 16` hold the recursor's CREC `Rv`, its list base `basev` and the recursion depth `dv`, as the prologue
and `env_find`'s answer left them.

`na` is the spine's argument count (`r12`), `ex` the expression handle (`rbx`), `hi` the word index of the
expression head's const node in the image (`r13`), from which `movl 12(%r15,%r13,8), %edx` reads the const's
level list `us`. -/
theorem ira_room {k0 : Nat} (hk : XInfixAt code_iota_rec_at k0) {n : Nat}
    (hir : (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (y : KArgs (KView.withEnv W) HD) (t : MachineData) (s : MachineData)
    (xg : KImg (KView.withEnv W)) (σ : RState) (φ : Nat)
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (A Fr : SepProp)
    (bp Rv basev dv : BitVec 64) (ex na hi : Nat)
    (hrsp : s.regs.rsp.toBitVec = bp) (hbp : s.regs.rbp.toBitVec = bp)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (bufSz na))
    (hrax : s.regs.rax.toBitVec.toNat = bp.toNat - y.lim.toNat) (hlimbp : y.lim.toNat ≤ bp.toNat)
    (hrbx : s.regs.rbx.toBitVec.toNat = ex) (hex32 : ex < 2 ^ 32)
    (hr12 : s.regs.r12.toBitVec.toNat = na) (hr13 : s.regs.r13.toBitVec.toNat = hi)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hdf : s.df = false) (hkept : Kept t s)
    (ht14 : s.regs.r14 = t.regs.r14) (ht15 : s.regs.r15 = t.regs.r15)
    (hal : bp.toNat % 16 = 0)
    (harea : StackArea y.lo bp) (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hfacc : RdOK bp 24)
    (hna32 : na < 2 ^ 32)
    (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) (cn us : Handle)
    (hex : (σ.store.viewE? ex).isSome) (hargs : Red.numArgsS σ.store ex 0 = some na)
    (hmI1 : mI + 1 ≤ na) (hcn : cn = cv.name) (hty : (σ.store.decodeE cv.type).isSome)
    (hctor : ∀ rl ∈ rules, IsName σ.store rl.ctor) (hname : IsName σ.store cv.name)
    (hfire : ∀ rl ∈ rules, FireLive σ.store rl.fire)
    (hlps : σ.store.lsLen? us = some cv.lps.length) (hus32 : us < 2 ^ 32)
    (hcrec : CRecAt xg.env (CInfoH.recInfo cv mI rP isK rules) Rv basev)
    (hus : xg.img.us.getD (hi + 3) 0#32 = BitVec.ofNat 32 us)
    (hi32 : hi < 2 ^ 32) (hiw : hi + 3 < xg.img.us.length)
    (hdv : dv.toNat = y.a.d) (hd64 : y.a.d < 2 ^ 64)
    (hrep : KRep (KView.withEnv W) y.fe xg σ) (hacc : KAcc (KView.withEnv W) y.S y.B xg)
    (hφ : φ ≤ n) (htop : φ ≤ fuelTop) (hext : y.σ.store.Ext σ.store)
    (hent : A ⊢ bp ↦₆₄ Rv ∗ (bp + 8#64) ↦₆₄ basev ∗ (bp + 16#64) ↦₆₄ dv ∗
      (KCells (KView.withEnv W) y.S y.B xg ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo (bp.toNat - y.lo.toNat) ∗ Fr))
    (hexh : ∀ st : MachineData, st.regs.r14 = t.regs.r14 → st.regs.r15 = t.regs.r15 → st.df = false →
      Kept t st → (st.dmem ⊨ SepProp.anyHeap ∗ Fr) → E (Kraken.Labels.label! "cl_exhausted") st)
    (hgive : ∀ (t' : MachineData) (a' : Int64) (st : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt t' a' st.noMem → t'.regs.r14 = t.regs.r14 →
      t'.regs.r15 = t.regs.r15 → Kept t t' → (st.dmem ⊨ SepProp.anyHeap ∗ Fr) → E a' st)
    (hret : ∀ (st : MachineData) (v : Option Handle) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat)
        (vs : List (BitVec 32)),
      iotaRecHF2 y.fe y.e (K y.fe n y.e) y.a.d cn us cv mI rP isK rules (hs vs).toArray σ = .ok (v, σ') →
      Red.appArgsAccS σ.store ex [] = some (hs vs) →
      resOH v σ' st.noMem → KRep (KView.withEnv W) y.fe x' σ' → KGeom (KView.withEnv W) xg x' →
      σ.store.Ext σ'.store → φ' ≤ φ → ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store xg.img x'.img → st.regs.rsp.toBitVec = bp - BitVec.ofNat 64 (bufSz na) →
      st.regs.rbp.toBitVec = bp → st.df = false → Kept t st →
      st.regs.r14 = t.regs.r14 → st.regs.r15 = t.regs.r15 →
      (st.dmem ⊨ bp ↦₆₄ Rv ∗ (bp + 8#64) ↦₆₄ basev ∗ (bp + 16#64) ↦₆₄ dv ∗
        (KCells (KView.withEnv W) y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗
          memRegion y.lo ((bp - BitVec.ofNat 64 (bufSz na)).toNat - y.lo.toNat) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (bp - BitVec.ofNat 64 (bufSz na)) vs ∗
          memRegion (bp - BitVec.ofNat 64 (bufSz na) + BitVec.ofNat 64 (4 * na))
            (bufSz na - 4 * na) ∗ Fr)) →
      y.lo.toNat + bufSz na ≤ bp.toNat →
      E (Kraken.Labels.label! "iota_rec_at__ret") st) :
    wpS b1 Q E s (SepProp.Satisfies A) := by
  have hbsz34 : WhnfCore.bufSz na < 2 ^ 35 := bufSz_lt hna32
  have hbsz64 : WhnfCore.bufSz na < 2 ^ 64 := by lia
  have hrcxN : s.regs.rcx.toBitVec.toNat = WhnfCore.bufSz na := by
    rw [hrcx]; exact lit_toNat hbsz64
  have hbufeq : s.regs.rsp.toBitVec - s.regs.rcx.toBitVec = bp - BitVec.ofNat 64 (WhnfCore.bufSz na) := by
    rw [hrsp, hrcx]
  xrun hk
  ·
    intro m hm
    exact hexh _ ht14 ht15 hdf hkept (end_any hm (SepProp.entails_trans hent (by xent)))
  ·
    rename_i hroom
    have hge : WhnfCore.bufSz na ≤ bp.toNat - y.lim.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hroom
      rwa [hrcxN, hrax] at hroom
    have hlo2 : y.lo.toNat + WhnfCore.bufSz na ≤ bp.toNat := by
      unfold cStackSlack at hlo; lia
    refine ConLecheX86.Prove.F7.WhnfCore.R4.wpS_buf (k := na) (B := WhnfCore.bufSz na) (lo := y.lo) (pp := bp)
      (F := bp ↦₆₄ Rv ∗ (bp + 8#64) ↦₆₄ basev ∗ (bp + 16#64) ↦₆₄ dv ∗
        KCells (KView.withEnv W) y.S y.B xg ∗ KnotWords y.S y.lim φ y.e ∗ Fr)
      (bufSz_le na) hlo2 (SepProp.entails_trans hent (by xent)) ?_
    intro old hold
    obtain ⟨buf, hbufdef⟩ : ∃ b : BitVec 64, b = bp - BitVec.ofNat 64 (WhnfCore.bufSz na) := ⟨_, rfl⟩
    rw [← hbufdef]
    rw [← hbufdef] at hbufeq
    have hbpLt := bp.isLt
    have hbufN : buf.toNat = bp.toNat - WhnfCore.bufSz na := by
      rw [hbufdef]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    have hslack : y.lo.toNat + (WhnfCore.bufSz na + 8) ≤ bp.toNat := by
      unfold cStackSlack at hlo; lia
    have hbufwr : WrOK buf (4 * na) :=
      ConLecheX86.Prove.F7.WhnfCore.R4.stack_wr harea (by have := bufSz_le na; lia) (by have := bufSz_le na; lia)
    have harea8 : StackArea y.lo (buf - 8#64) := by
      have h := harea.below (n := WhnfCore.bufSz na + 8) hslack
      rwa [show bp - BitVec.ofNat 64 (WhnfCore.bufSz na + 8) = buf - 8#64 from by
        apply BitVec.eq_of_toNat_eq
        simp only [hbufdef, BitVec.toNat_sub, BitVec.toNat_ofNat]
        lia] at h
    have hal16 : buf.toNat % 16 = 0 := by
      have := bufSz_mod na; lia
    have hrdiN : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = ex := by
      simp only [BitVec.toNat_setWidth]
      rw [hrbx]
      lia
    refine wpS_callSpineFill (KView.withEnv W) (F := memRegion (buf + BitVec.ofNat 64 (4 * na))
        (WhnfCore.bufSz na - 4 * na) ∗ bp ↦₆₄ Rv ∗ (bp + 8#64) ↦₆₄ basev ∗ (bp + 16#64) ↦₆₄ dv ∗ Fr)
      (by xtgt) hsf y xg σ φ emp ex buf na old ?hmem ?h14 ?h15 ?hrdi ?hrsi ?hrdx ?he ?hk ?hold ?hbuf ?hwr
      ?hrep ?hacc ?harea ?hlo8 ?hal ?hdf ?hret
    case hmem =>
      show _ ⊢ KAt (KView.withEnv W) y xg φ emp (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec) _
      rw [hbufeq]
      simp only [KAt, emp_sepConj]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hrdi => exact hrdiN
    case hrsi => exact hbufeq
    case hrdx => exact hr12
    case he => exact hex
    case hk => exact hargs
    case hold => exact hold
    case hbuf => have := bufSz_le na; lia
    case hwr => exact hbufwr
    case hrep => exact hrep
    case hacc => exact hacc
    case harea =>
      show StackArea y.lo (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec - 8#64)
      rw [hbufeq]; exact harea8
    case hlo8 =>
      show y.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec).toNat
      rw [hbufeq]; lia
    case hal =>
      show (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec).toNat % 16 = 0
      rw [hbufeq]; exact hal16
    case hdf => exact hdf
    case hret =>
      intro s2 args hargsA
      obtain ⟨hargsL, hargsLive⟩ := args_facts hrep.1.wf ex hargsA hargs
      rw [List.length_nil, Nat.zero_add] at hargsL
      have hlt32 : ∀ a0 ∈ args, a0 < 2 ^ 32 := by
        intro a0 ha0
        rcases hargsLive a0 ha0 with h | h
        · exact absurd h List.not_mem_nil
        · exact h.lt32 hrep.1.wf
      have hr13L := s.regs.r13.toBitVec.isLt
      have hadr : s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 12#64
          = y.B + BitVec.ofNat 64 (4 * (hi + 3)) := by
        rw [← h15]
        have h13 : s.regs.r13.toBitVec.toNat = hi := hr13
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hBrd : RdOK y.B (4 * xg.img.us.length) := hacc.1.2.1
      have hoff : (s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 12#64 - y.B).toNat = 4 * hi + 12 := by
        rw [hadr]
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        have := y.B.isLt
        lia
      have hrdok : RdOK (s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 12#64) 4 :=
        hBrd.within (by rw [hoff]; lia)
      simp only [KAt, emp_sepConj]
      rw [← hbp]
      have hfacc' : RdOK s.regs.rbp.toBitVec 24 := by rw [hbp]; exact hfacc
      xnorm_at hfacc'
      refine wpS_rd (memRd_u32U (a := y.B) (us := xg.img.us) (j := hi + 3)
        (by simp only [KCells, StoreCells2]; xent) hadr hiw)
        (fun hrd => ?_)
      rw [hus] at hrd
      xnorm_at hrd
      xnorm_at hrdok
      xrun hk
      refine wpS_callKX (KView.withEnv W) (F := memRegion (buf + BitVec.ofNat 64 (4 * na))
          (WhnfCore.bufSz na - 4 * na) ∗ s.regs.rbp.toBitVec ↦₆₄ Rv ∗
          (s.regs.rbp.toBitVec + 8#64) ↦₆₄ basev ∗ (s.regs.rbp.toBitVec + 16#64) ↦₆₄ dv ∗ Fr)
        (by xtgt) hir
        (⟨y.S, y.B, y.fe, xg, σ, φ, y.e, y.lo, y.lim,
          ⟨Rv, basev, us, buf, List.map (BitVec.ofNat 32) args, y.a.d, cn, cv, mI, rP, isK, rules⟩⟩
          : KArgs (KView.withEnv W) IRA)
        ?hmem ?h14 ?h15 ?hregs ?hxi ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [KAt, iotaRecSig, BufCells]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, hlps, ?_, hcn, hty, hctor, hname, hfire⟩
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 us)).toNat = us
          have hu64 : us < 2 ^ 64 := Nat.lt_of_lt_of_le hus32 (Nat.pow_le_pow_right (by lia) (by lia))
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hus32, Nat.mod_eq_of_lt hu64]
        · show s.regs.rsp.toBitVec - s.regs.rcx.toBitVec = buf
          exact hbufeq
        · show s.regs.r12.toBitVec.toNat = (List.map (BitVec.ofNat 32) args).length
          rw [List.length_map, hargsL]; exact hr12
        · show (dv : BitVec 64).toNat = y.a.d
          exact hdv
        · refine ⟨?_, ?_, ?_, ?_⟩
          · show buf.toNat % 4 = 0
            have e1 := hbufN
            have e2 := bufSz_mod na
            have e3 := hal
            have e4 := hlo2
            lia
          · show buf.toNat + 4 * (List.map (BitVec.ofNat 32) args).length < 2 ^ 64
            rw [List.length_map, hargsL]
            have e1 := hbufN
            have e2 := bufSz_le na
            have e3 := hlo2
            have e4 := hbpLt
            lia
          · show (List.map (BitVec.ofNat 32) args).length < 2 ^ 32
            rw [List.length_map, hargsL]; exact hna32
          · intro v hv
            obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hv
            rcases hargsLive a0 ha0 with h | h
            · exact absurd h (List.not_mem_nil)
            · have h32 : a0 < 2 ^ 32 := h.lt32 hrep.1.wf
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
        · rw [List.length_map, hargsL]; exact hmI1
      case hxi => exact hcrec
      case hrep => exact hrep
      case hn => exact hφ
      case htop => exact htop
      case hlo => exact hlo
      case hneed =>
        show y.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec).toNat
        rw [hbufeq]; lia
      case hacc => exact hacc
      case hxacc =>
        show RdOK buf (4 * (List.map (BitVec.ofNat 32) args).length)
        rw [List.length_map, hargsL]
        exact RdOK.of_wr hbufwr
      case harea =>
        show StackArea y.lo (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec - 8#64)
        rw [hbufeq]; exact harea8
      case hal =>
        show (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec).toNat % 16 = 0
        rw [hbufeq]; exact hal16
      case hdf => first | rfl | exact hdf | assumption
      case hret =>
        intro st v σ' x' φ' hM hres hrep' hgeo hext hφ' hext_pk
        simp only [KAt, iotaRecSig, BufCells]
        refine wpS_jmp ?_
        intro m hm
        refine hret _ v σ' x' φ' (List.map (BitVec.ofNat 32) args) hM ?hsvs hres hrep' hgeo hext hφ' hext_pk
          ?hrsp ?hrbp ?hdf2 ?hkept2 ?h14b ?h15b ?hm2 hlo2
        case hsvs => rw [hs_map_ofNat args hlt32]; exact hargsA
        case hrsp => rw [← hbufdef]; exact hbufeq
        case hrbp => exact hbp
        case hdf2 => first | rfl | exact hdf | assumption
        case hkept2 => first | exact hkept | assumption
        case h14b => exact ht14
        case h15b => exact ht15
        case hm2 =>
          rw [hbufeq] at hm
          rw [← hbufdef, ← hbp]
          exact SepProp.Satisfies.mono (by xent) hm
      case hend =>
        intro ra' a' st hg hm'
        exact hgive _ _ _ hg (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact ht14) (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact ht15)
          hkept (any_drop hm' (by xent))

end ConLecheX86.F2.Prove.F7.Ira.Tail
