import ConLecheX86.F2.Prove.F11.Nest.PosCuts
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Prove.F11.MentionsGo
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.PosHole
open_if_ns ConLecheX86.Prove.F11.Nest.PosHole
open_if_ns ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Pos

/-! ## Reading a word of a read-only word list -/

/-- A read-only word list around cell `j`, in the shape `WordsAt`'s side-goal search wants. -/
theorem wordsRO_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄ᵣ* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗
      ((a ↦₆₄ᵣ* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ᵣ* ws.drop (j + 1))) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a ws j hj, ConLecheX86.WordArrays.ofNat_mul8, sepConj_left_comm]

private theorem addr_idx {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 8 = 0) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; lia

private theorem addr_at {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) := by
  rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; lia

/-- A 64-bit load inside a read-only word list. -/
@[xside] theorem MemRd.of_words64RO_in {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD (off / 8) 0#64) := by
  rw [addr_idx hk hal]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts64RO h

/-- A load of any width at the start of a word of a read-only word list. -/
@[xside] theorem MemRd.of_words64RO_in_low {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)}
    {off : Nat} {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD (off / 8) 0#64).setWidth w.bits) := by
  rw [addr_idx hk hal]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts64RO_low h

/-- A narrow load at a byte offset (not 0) inside a word of a read-only word list (`movl 28(%rdx)` on the
`PH_NIDX` field of a PROG hole). -/
@[xside] theorem MemRd.of_words64RO_in_at {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)}
    {off : Nat} {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (_hnz : off % 8 ≠ 0)
    (hw : off % 8 + w.bytes ≤ 8) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w (((ws.getD (off / 8) 0#64) >>> (8 * (off % 8))).setWidth w.bits) := by
  rw [addr_at hk]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  rw [← X86WP.Heap.wordOfBytes_bytesW64 _ _ _ hw]
  exact X86WP.Heap.MemRd.of_pts64RO_at h hw

/-! ## Reading a cell of a read-only u32 list at an index register -/

/-- A read-only u32 list around cell `j`, a machine word, in the shape the side-goal search wants. -/
theorem words32RO_cellB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    (a ↦₃₂ᵣ* vs) = ((a + j * 4#64) ↦₃₂ᵣ vs.getD j.toNat 0#32) ∗
      ((a ↦₃₂ᵣ* vs.take j.toNat) ∗ ((a + j * 4#64 + 4#64) ↦₃₂ᵣ* vs.drop (j.toNat + 1))) := by
  rw [ConLecheX86.Prove.F9.words32RO_splitB a j vs hj]
  exact sepConj_left_comm _ _ _

/-- `movl (%a,%idx,4), r`: cell `idx` of a read-only u32 list at `a` (`NC_NIDXS`). -/
@[xside] theorem MemRd.of_h32RO_ix0 {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    (hk : ea = e) (hf : X86WP.Heap.Ix0Form e a idx 4) (h : P ⊢ (a ↦₃₂ᵣ* vs) ∗ F)
    (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD idx.toNat 0#32) := by
  subst hk; simp only [X86WP.Heap.Ix0Form] at hf; subst hf
  rw [words32RO_cellB a idx vs hb, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts32RO h

theorem rootHoles_length (ctx : NestCtx) : ctx.rootHoles.length = ctx.names.length := by
  simp only [NestCtx.rootHoles, List.length_mapIdx]

/-- **A root-frame hole**: `nP ≤ i < nP + |names|`; its index count is `NC_NIDXS[i - nP]`. -/
theorem nestHoleAt_root {ctx : NestCtx} {prog : List NestHole} {i : Nat} (h1 : ctx.nP ≤ i)
    (h2 : i - ctx.nP < ctx.names.length) :
    ∃ hl : NestHole, nestHoleAt ctx prog i = some hl ∧ hl.nIdx = ctx.nIdxs.getD (i - ctx.nP) 0 := by
  have hj : i - ctx.nP < ctx.rootHoles.length := by rw [rootHoles_length]; exact h2
  refine ⟨ctx.rootHoles[i - ctx.nP], ?_, ?_⟩
  · unfold nestHoleAt
    rw [if_pos h1, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  · simp only [NestCtx.rootHoles, List.getElem_mapIdx]

/-- **A PROG hole**: `nP + |names| ≤ i` and `j = i - nP - |names| < |prog|`; the hole is `prog[j]`, whose
index count the text reads from its `PH_NIDX` word. -/
theorem nestHoleAt_prog {ctx : NestCtx} {prog : List NestHole} {i : Nat}
    (h1 : ctx.nP + ctx.names.length ≤ i) (h2 : i - ctx.nP - ctx.names.length < prog.length) :
    ∃ hl : NestHole, nestHoleAt ctx prog i = some hl ∧
      hl = prog[i - ctx.nP - ctx.names.length] := by
  have hle : ctx.rootHoles.length ≤ i - ctx.nP := by rw [rootHoles_length]; lia
  have hj : i - ctx.nP - ctx.rootHoles.length < prog.length := by rw [rootHoles_length]; exact h2
  refine ⟨prog[i - ctx.nP - ctx.rootHoles.length], ?_, ?_⟩
  · unfold nestHoleAt
    rw [if_pos (by lia), List.getElem?_append_right hle, List.getElem?_eq_getElem hj]
  · congr 1
    rw [rootHoles_length]

/-! ## The regions -/

open ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Pos
open ConLecheX86.Prove.Exit (GiveUp)
open_if_ns ConLecheX86.F2.Prove.F11.Nest.PosFileCode

theorem u64At_lo_nat {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32) :
    (us.getD j 0#32).toNat = a := by
  have hn := congrArg BitVec.toNat h
  unfold u64At pack at hn
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat] at hn
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  show (us.getD j 0).toNat = a
  lia

theorem ix4_addr2 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + BitVec.ofNat 64 (4 * (n + 2)) = a + idx * 4#64 + 8#64 := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, hi]
  lia

variable (T : TierI) [XHost]

omit [XHost] in
theorem addr32_succ (H : BitVec 64) (j : Nat) :
    H + 32#64 + BitVec.ofNat 64 (32 * j) = H + BitVec.ofNat 64 (32 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 32 + BitVec.ofNat 64 (32 * j) = BitVec.ofNat 64 (32 * (j + 1))
  rw [BitVec.ofNat_add_ofNat]; congr 1; lia

/-- The holes of a PROG around hole `j`. -/
theorem holesNRO_split : ∀ (H : BitVec 64) (prog : List NestHole) (j : Nat) (hj : j < prog.length),
    HolesNRO H prog = HolesNRO H (prog.take j) ∗
      (HoleNRO (H + BitVec.ofNat 64 (32 * j)) (prog[j]'hj) ∗
        HolesNRO (H + BitVec.ofNat 64 (32 * j) + 32#64) (prog.drop (j + 1)))
  | _, [], _, hj => absurd hj (by simp)
  | H, hl :: hs, 0, _ => by
    simp only [HolesNRO, List.take_zero, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
      Nat.mul_zero, emp_sepConj]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  | H, hl :: hs, j + 1, hj => by
    have hj' : j < hs.length := by simp only [List.length_cons] at hj; lia
    simp only [HolesNRO, List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons,
      holesNRO_split (H + 32#64) hs j hj', addr32_succ, sepConj_assoc]

omit [XHost] in
/-- A give-up leaves any heap. -/
theorem end_any' {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

set_option maxHeartbeats 400000 in
/-- **`ib_nest_pos__hole`: the hole index and the root frame's holes.** -/
theorem r_hole' {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : ConLecheX86.F2.Prove.F11.Nest.Pos.WAt T) (q : SpAt) (i : Nat) (fw : List (BitVec 64)) :
    (ConLecheX86.F2.Prove.F11.Nest.Pos.cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.hole u q i fw) := by
  xenter hk
  obtain ⟨hregs, hwok, hspok, hhdf, hslot, hspslot, hfix, hrax⟩ := hpre
  obtain ⟨ty, hview⟩ := hhdf
  have hok : StoreImgOK2 u.σ.store u.x.img := hwok.rep.1
  obtain ⟨-, hfld, -, hhdU, hhd32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hview
  have hi32 : i < 2 ^ 32 := ConLecheX86.Prove.F11.MentionsGo.fvar_idx_lt hok.wf hview
  have hfld' : u64At u.x.img.us (q.hd + 2) = pack i ty := hfld
  have hu2 : (u.x.img.us.getD (q.hd + 2) 0#32).toNat = i := u64At_lo_nat hfld' hi32
  have h3 : 3 ≤ (Node.e (.fvar i ty)).units := by
    unfold Node.units; split
    · lia
    · have := ConLecheX86.Prove.Store.two_le_words (Node.e (.fvar i ty)); lia
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hregs.r14]; exact hfix.S
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hregs.r15]; exact hfix.B
  have hi2 : @LT.lt Nat instLTNat (q.hd + 2) u.x.img.us.length := by lia
  have ha2 : x.B + BitVec.ofNat 64 (4 * (q.hd + 2)) =
      s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 8#64 := by
    rw [← h15]; exact ix4_addr2 _ _ _ hrax
  have hB : RdOK x.B (4 * u.x.img.us.length) := hwok.acc.1.2.1
  have hrdB : RdOK s.regs.r15.toBitVec (4 * u.x.img.us.length) := by rw [h15]; exact hB
  have hrdS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hwok.acc.1.1
  simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.PosMem, ConLecheX86.F2.Prove.F11.Nest.Pos.PosRecs, NctxFix, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_sepExists fun cw => wpS_pureL fun hcw => ?_
  rw [show NsRO (cw.getD 5 0#64) x.a.ctx.nIdxs =
      (∃∗ vs : List (BitVec 32), ⌜List.map BitVec.toNat vs = x.a.ctx.nIdxs ∧
        RdOK (cw.getD 5 0#64) (4 * vs.length)⌝ ∗ ((cw.getD 5 0#64) ↦₃₂ᵣ* vs)) from rfl]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_sepExists fun ns => wpS_pureL fun hns => ?_
  have hrdC : RdOK s.regs.rbx.toBitVec 88 := by rw [hregs.rbx]; exact hcw.2.2.2.2.2.2.2.2.2.2.2.2
  have hAi : (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)).toNat = i := by
    rw [BitVec.toNat_setWidth, hu2]; lia
  have hBn : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = x.a.ctx.nP := by
    rw [← hcw.2.2.1]; simp only [hi32, BitVec.toNat_setWidth]; lia
  have hCn : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat = x.a.ctx.names.length := by
    rw [← hcw.2.1]; simp only [lo32, BitVec.toNat_setWidth, BitVec.ushiftRight_zero]; lia
  have hnsl : ns.length = x.a.ctx.names.length := by
    rw [← hcw.2.2.2.2.1, ← hns.1, List.length_map]
  rw [X86WP.Heap.WordList.words32_cell x.B u.x.img.us (q.hd + 2) hi2, ha2, ← hregs.rbx]
  xstep 9
  · xend
    exact Or.inr ⟨⟨GiveUp.reject, hregs.r14, hregs.r15, hregs.df, hregs.kept⟩, end_any' hm (by xent)⟩
  · have hjb : (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))) = false := by assumption
    have hjae : BitVec.ult ((BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)) -
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)))) (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))) = false := by assumption
    have hnP : x.a.ctx.nP ≤ i := by
      have h := hjb; simp only [BitVec.ult, decide_eq_false_iff_not] at h; lia
    have hsub : ((BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)) -
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)))).toNat = i - x.a.ctx.nP := by
      rw [BitVec.toNat_sub, hAi, hBn]; lia
    have hge : x.a.ctx.nP + x.a.ctx.names.length ≤ i := by
      have h := hjae; simp only [BitVec.ult, decide_eq_false_iff_not] at h
      rw [hsub, hCn] at h; lia
    xcut (ConLecheX86.F2.Prove.F11.Nest.Pos.Cut.phole u q i fw)
    ·
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hwok, hspok, ⟨ty, hview⟩, hslot, hspslot, hfix,
        hge, ?_, ?_⟩
      · xn hregs.rsp
      · xn hregs.rbx
      · xn hregs.rbp
      · xn hregs.r12
      · xn hregs.r13
      · xn hregs.r14
      · xn hregs.r15
      · xn hregs.df
      · exact hregs.kept
      · xnormt
        exact hsub
      · xn hCn
    ·
      refine SepProp.Satisfies.mono ?_ hm
      simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.PosMem, ConLecheX86.F2.Prove.F11.Nest.Pos.PosRecs, NctxFix, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine Entails.sepExists_right cw (Entails.pure_right hcw ?_)
      rw [show NsRO (cw.getD 5 0#64) x.a.ctx.nIdxs =
          (∃∗ vs : List (BitVec 32), ⌜List.map BitVec.toNat vs = x.a.ctx.nIdxs ∧
            RdOK (cw.getD 5 0#64) (4 * vs.length)⌝ ∗ ((cw.getD 5 0#64) ↦₃₂ᵣ* vs)) from rfl]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine Entails.sepExists_right ns (Entails.pure_right hns ?_)
      rw [X86WP.Heap.WordList.words32_cell x.B u.x.img.us (q.hd + 2) hi2, ha2, ← hregs.rbx]
      xnormt
      xent
    · simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.posMeas, X86WP.Loop.lex, mW]
      lia
  · have hjb : (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))) = false := by assumption
    have hjae : BitVec.ult ((BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)) -
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)))) (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))) = true := by assumption
    have hnP : x.a.ctx.nP ≤ i := by
      have h := hjb; simp only [BitVec.ult, decide_eq_false_iff_not] at h; lia
    have hsub : ((BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)) -
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)))).toNat = i - x.a.ctx.nP := by
      rw [BitVec.toNat_sub, hAi, hBn]; lia
    have hlt : i - x.a.ctx.nP < x.a.ctx.names.length := by
      have h := hjae; simp only [BitVec.ult, decide_eq_true_eq] at h
      rw [hsub, hCn] at h; exact h
    have hbnd : ((BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)) -
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)))).toNat < ns.length := by
      rw [hsub, hnsl]; exact hlt
    have hj : i - x.a.ctx.nP < ns.length := by rw [hnsl]; exact hlt
    have hmap : (ns.getD (i - x.a.ctx.nP) 0#32).toNat = x.a.ctx.nIdxs.getD (i - x.a.ctx.nP) 0 := by
      rw [← hns.1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some]
    have hnIdx32 : x.a.ctx.nIdxs.getD (i - x.a.ctx.nP) 0 < 2 ^ 32 := by
      rw [← hmap]; exact (ns.getD (i - x.a.ctx.nP) 0#32).isLt
    have hrdNs : RdOK (cw.getD 5 0#64) (4 * ns.length) := hns.2
    rw [ConLecheX86.Prove.F9.words32RO_splitB (cw.getD 5 0#64)
      (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32) -
        BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))) ns hbnd]
    xrun hk
    xcut (ConLecheX86.F2.Prove.F11.Nest.Pos.Cut.hargs u q i (x.a.ctx.nIdxs.getD (i - x.a.ctx.nP) 0) fw)
    ·
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hwok, hspok, ⟨ty, hview⟩,
        nestHoleAt_root hnP hlt, hslot, hspslot, hfix, ?_⟩
      · xn hregs.rsp
      · xn hregs.rbx
      · xn hregs.rbp
      · xn hregs.r12
      · xn hregs.r13
      · xn hregs.r14
      · xn hregs.r15
      · xn hregs.df
      · exact hregs.kept
      · xnormt
        rw [hsub, BitVec.toNat_setWidth, hmap]
        have h32 := hnIdx32
        lia
    ·
      refine SepProp.Satisfies.mono ?_ hm
      simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.PosMem, ConLecheX86.F2.Prove.F11.Nest.Pos.PosRecs, NctxFix, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine Entails.sepExists_right cw (Entails.pure_right hcw ?_)
      rw [show NsRO (cw.getD 5 0#64) x.a.ctx.nIdxs =
          (∃∗ vs : List (BitVec 32), ⌜List.map BitVec.toNat vs = x.a.ctx.nIdxs ∧
            RdOK (cw.getD 5 0#64) (4 * vs.length)⌝ ∗ ((cw.getD 5 0#64) ↦₃₂ᵣ* vs)) from rfl]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine Entails.sepExists_right ns (Entails.pure_right hns ?_)
      rw [X86WP.Heap.WordList.words32_cell x.B u.x.img.us (q.hd + 2) hi2, ha2, ← hregs.rbx,
        ConLecheX86.Prove.F9.words32RO_splitB (cw.getD 5 0#64)
          (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32) -
            BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))) ns hbnd]
      xnormt
      xent
    · simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.posMeas, X86WP.Loop.lex, mW]
      lia

private theorem addr_mid8 (a b : BitVec 64) : a + 8#64 + b = a + b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- `PH_NIDX` (4 bytes at 28) lies inside the hole's 32: the offset goal of `RdOK.within` at the block's two
address forms. -/
private theorem off_nidx (z : BitVec 64) : ((z + 36#64) - (z + 8#64)).toNat + 4 ≤ 32 := by
  rw [X86WP.add_sub_add_cancel]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **`ib_nest_pos__phole`: the PROG's holes.** -/
theorem r_phole' {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : ConLecheX86.F2.Prove.F11.Nest.Pos.WAt T) (q : SpAt) (i : Nat) (fw : List (BitVec 64)) :
    (ConLecheX86.F2.Prove.F11.Nest.Pos.cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.phole u q i fw) := by
  xenter hk
  obtain ⟨hregs, hwok, hspok, hhdf, hslot, hspslot, hfix, hge, hrax, hrcx⟩ := hpre
  have hfwlen : fw.length = 9 := hslot.len
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have hn := hfix.need; have hc' := hfix.ndc; lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hfix.area.guard h104
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec by rw [hregs.rbp]] at hsr hsw
  have hraxb := s.regs.rax.toBitVec.isLt
  have hrcxb := s.regs.rcx.toBitVec.isLt
  have hjn : (s.regs.rax.toBitVec - s.regs.rcx.toBitVec).toNat =
      i - x.a.ctx.nP - x.a.ctx.names.length := by
    rw [BitVec.toNat_sub, hrax, hrcx]; lia
  have hshl : (s.regs.rax.toBitVec - s.regs.rcx.toBitVec) <<< 5 =
      BitVec.ofNat 64 (32 * (i - x.a.ctx.nP - x.a.ctx.names.length)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hjn, Nat.shiftLeft_eq]
    lia
  simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.PosMem, ConLecheX86.F2.Prove.F11.Nest.Pos.PosRecs, SlotW, ProgRO, ← hregs.rbp, ← hslot.prog]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_sepExists fun pw => wpS_pureL fun hpw => ?_
  have hrdP : RdOK (fw.getD 4 0#64) 8 := hpw.2
  xstep 5
  · xend
    exact Or.inr ⟨⟨GiveUp.reject, hregs.r14, hregs.r15, hregs.df, hregs.kept⟩, end_any' hm (by xent)⟩
  · have hult : BitVec.ult (s.regs.rax.toBitVec - s.regs.rcx.toBitVec) pw = true := by assumption
    have hjp : i - x.a.ctx.nP - x.a.ctx.names.length < x.a.prog.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hult
      rw [hjn, hpw.1] at hult
      exact hult
    rw [holesNRO_split (fw.getD 4 0#64 + 8#64) x.a.prog _ hjp,
      addr_mid8 (fw.getD 4 0#64) (BitVec.ofNat 64 (32 * (i - x.a.ctx.nP - x.a.ctx.names.length))),
      ← hshl]
    simp only [HoleNRO]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine wpS_sepExists fun hw => wpS_pureL fun hhw => ?_
    have hwlen : hw.length = 4 := hhw.1.1
    have hrd28 : RdOK (fw.getD 4 0#64 +
        (s.regs.rax.toBitVec - s.regs.rcx.toBitVec) <<< 5 + 36#64) 4 :=
      RdOK.within hhw.1.2.2.2.2 (off_nidx _)
    have hnidx : (BitVec.setWidth 32 (hw.getD 3 0#64 >>> 32)).toNat =
        (x.a.prog[i - x.a.ctx.nP - x.a.ctx.names.length]'hjp).nIdx := hhw.2.2
    have hrdx : (BitVec.setWidth 64 (BitVec.setWidth 32 (hw.getD 3 0#64 >>> 32))).toNat =
        (x.a.prog[i - x.a.ctx.nP - x.a.ctx.names.length]'hjp).nIdx := by
      rw [← hnidx]; simp only [BitVec.toNat_setWidth]; lia
    xrun hk
    xcut (ConLecheX86.F2.Prove.F11.Nest.Pos.Cut.hargs u q i (x.a.prog[i - x.a.ctx.nP - x.a.ctx.names.length]'hjp).nIdx fw)
    ·
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hwok, hspok, hhdf, ?_, hslot, hspslot, hfix, ?_⟩
      · xn hregs.rsp
      · xn hregs.rbx
      · xn hregs.rbp
      · xn hregs.r12
      · xn hregs.r13
      · xn hregs.r14
      · xn hregs.r15
      · xn hregs.df
      · exact hregs.kept
      · obtain ⟨hl, hsome, heq⟩ := nestHoleAt_prog hge hjp
        exact ⟨hl, hsome, by rw [heq]⟩
      · xnormt
        exact hrdx
    ·
      refine SepProp.Satisfies.mono ?_ hm
      simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.PosMem, ConLecheX86.F2.Prove.F11.Nest.Pos.PosRecs, SlotW, ProgRO, ← hregs.rbp, ← hslot.prog]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine Entails.sepExists_right pw (Entails.pure_right hpw ?_)
      rw [holesNRO_split (fw.getD 4 0#64 + 8#64) x.a.prog _ hjp,
        addr_mid8 (fw.getD 4 0#64) (BitVec.ofNat 64 (32 * (i - x.a.ctx.nP - x.a.ctx.names.length))),
        ← hshl]
      simp only [HoleNRO]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine Entails.sepExists_right hw (Entails.pure_right hhw ?_)
      xnormt
      xent
    · simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.posMeas, X86WP.Loop.lex, mW]
      lia

end ConLecheX86.F2.Prove.F11.Nest.PosHole
