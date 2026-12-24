import ConLecheX86.F2.Prove.F11.Nest.PosCuts
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Prove.F11.MentionsGo
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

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

namespace ConLecheX86.F2.Prove.F11.Nest.PosHocc80L
open_if_ns ConLecheX86.Prove.F11.Nest.PosHocc80L
open_if_ns ConLecheX86.F2.Prove.F11.Nest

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

/-- A give-up leaves any heap. -/
theorem end_any' {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

end ConLecheX86.F2.Prove.F11.Nest.PosHocc80L

namespace ConLecheX86.F2.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.F2.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.F11.G4.P1 (hsRO_eq u32l)
open ConLecheX86.Prove.F9 (words32RO_splitB)
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]

set_option maxHeartbeats 4000000 in
/-- **`ib_nest_pos__hocc`: one round of the occurrence scan over the arguments.** -/
theorem r_hocc80 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.PosFileCode.fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (q : SpAt) (i nIdx j : Nat) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.hocc u q i nIdx j fw) := by
  xenter hk
  obtain ⟨hregs, hwok, hspok, hhdf, hhole, hhocc, hslot, hspslot, hnidx, hfix⟩ := hpre
  have hlen := hslot.len
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have hn := hfix.need; have hc' := hfix.ndc; lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hfix.area.guard h104
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec by rw [hregs.rbp]] at hsr hsw
  simp only [PosMem, SlotW, ← hregs.rbp]
  have hjle : j ≤ q.args.length := hhocc.jle
  have hcwl : q.args.length ≤ coreWalkFuel := hspok.len
  have hcwv : coreWalkFuel = 4000000000 := rfl
  have hj64 : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have hnargs : (fw.getD 5 0#64).toNat = q.args.length := hspslot.nargs
  xrun hk
  · rename_i hge
    have hge' : q.args.length ≤ j := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hregs.r12, hj64, hnargs] at hge
      exact hge
    have hjq : j = q.args.length := Nat.le_antisymm hjle hge'
    subst hjq
    xcut (Cut.hlen u q i nIdx fw)
    · exact ⟨⟨hregs.rsp, hregs.rbx, hregs.rbp, hregs.r12, hregs.r13, hregs.r14, hregs.r15, hregs.df,
        hregs.kept⟩, hwok, hspok, hhdf, hhole, hhocc, hslot, hspslot, hnidx, hfix⟩
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [PosMem, SlotW, ← hregs.rbp, memRegion_zero, emp_sepConj]
      xent
    · simp only [posMeas, lex, mW]; lia
  · rename_i hlt
    have hlt' : j < q.args.length := by
      simp only [BitVec.ult, decide_eq_true_eq, hregs.r12, hj64, hnargs] at hlt
      exact hlt
    have hr12 : s.regs.r12.toBitVec.toNat = j := by rw [hregs.r12]; exact hj64
    have hvl : j < (q.args.map (BitVec.ofNat 32)).length := by simp only [List.length_map]; exact hlt'
    have h4j : BitVec.ofNat 64 (4 * j) = s.regs.r12.toBitVec * 4#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr12]
      lia
    have hbs : 4 * q.args.length ≤ q.bs := by rw [hspok.bs]; exact le_round16 _
    have hroom := hspok.room
    have hslack := hfix.slack
    have hcs := hfix.cslack
    have hrsp104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hbuf : x.lo.toNat + (104 + q.bs) ≤ t.regs.rsp.toBitVec.toNat := by lia
    obtain ⟨hbr, _⟩ : StackAt (104 + q.bs) t.regs.rsp.toBitVec := hfix.area.guard hbuf
    have hspe : t.regs.rsp.toBitVec - BitVec.ofNat 64 (104 + q.bs) = s.regs.rsp.toBitVec := by
      rw [hregs.rsp, hspok.sp]
      apply BitVec.eq_of_toNat_eq
      have := t.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    rw [hspe] at hbr
    have hrdc : RdOK (s.regs.rsp.toBitVec + s.regs.r12.toBitVec * 4#64) 4 := by
      refine RdOK.within hbr ?_
      have : (s.regs.rsp.toBitVec + s.regs.r12.toBitVec * 4#64 - s.regs.rsp.toBitVec).toNat = 4 * j := by
        rw [show s.regs.rsp.toBitVec + s.regs.r12.toBitVec * 4#64 - s.regs.rsp.toBitVec =
          s.regs.r12.toBitVec * 4#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr12]
        lia
      lia
    simp only [PosRecs, NctxFix, SpineBuf]
    rw [X86WP.Heap.WordList.words32_cell q.sp _ j hvl, ← hregs.rsp, h4j]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine wpS_sepExists fun cw => wpS_pureL fun hcw => ?_
    have hrdC : RdOK s.regs.rbx.toBitVec 88 := by rw [hregs.rbx]; exact hcw.2.2.2.2.2.2.2.2.2.2.2.2
    rw [← hregs.rbx]
    xrunH hk
    have ha32 : q.args[j] < 2 ^ 32 := hspok.a32 _ (List.getElem_mem hlt')
    have halive : LiveE u.σ.store q.args[j] := hspok.live _ (List.getElem_mem hlt')
    have hcellv : (List.map (BitVec.ofNat 32) q.args).getD j 0#32 = BitVec.ofNat 32 q.args[j] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt', Option.map_some,
        Option.getD_some]
    have hr8 : (BitVec.setWidth 64 ((List.map (BitVec.ofNat 32) q.args).getD j 0#32)).toNat = q.args[j] := by
      rw [hcellv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha32]
      exact Nat.mod_eq_of_lt (Nat.lt_trans ha32 (by decide))
    have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - (104 + q.bs) := by
      rw [← hspe]
      have := t.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    have hbs16 : q.bs % 16 = 0 := by rw [hspok.bs]; exact round16_mod _
    have hal8 := hfix.al
    have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := hfix.area.below (n := 104 + q.bs + 8) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (104 + q.bs + 8) = s.regs.rsp.toBitVec - 8#64 by
        rw [← hspe]; apply BitVec.eq_of_toNat_eq
        have := t.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        lia] at h
    xcallK hno with (⟨x.S, x.B, x.fe, u.x, u.σ, u.φ, false, x.lo, x.lim,
        ⟨cw.getD 1 0#64, x.a.ctx.names, x.a.ctx.nP, x.a.ctx.hiAt x.a.prog.length, q.args[j]⟩⟩ :
        ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.NestN.NOA) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => rw [hregs.r14]; exact hfix.S
    case h15 => rw [hregs.r15]; exact hfix.B
    case hregs =>
      refine ⟨rfl, ?_, ?_, ?_, hr8, halive, Nat.lt_trans hfix.k32 (by decide)⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat = x.a.ctx.names.length
        rw [← hcw.2.1]
        simp only [lo32, BitVec.toNat_setWidth, BitVec.ushiftRight_zero]
        lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = x.a.ctx.nP
        rw [← hcw.2.2.1]
        simp only [hi32, BitVec.toNat_setWidth]
        lia
      · exact hslot.hi
    case hrep => exact hwok.rep
    case hn => exact Nat.le_trans hwok.φle hfix.top
    case htop => exact Nat.le_trans hwok.φle hfix.top
    case hlo => exact hfix.slack
    case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hwok.acc
    case hxacc => trivial
    case harea => exact harea8
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hregs.df
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibKWC.out_end_of T (sig := npSig nd) (wpre := fun x => NsCells x.C x.ns) (w := nestW T (·.ns))
        (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
        hg' ?_ ?_ hregs.kept ?_))
      · rw [callEntry_r14]; exact hregs.r14
      · rw [callEntry_r15]; exact hregs.r15
      · exact PosHocc80L.end_any' hm' (by xent)
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hr1 : s1.regs.rax.toBitVec.toNat = v.toNat := hres1
      have hM1 : @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) q.args[j] u.σ =
          .ok (v, σ1) := hm1
      have hG1 : ConLecheX86.F2.Prove.F7.KGeom T.V u.x x1 := hgeo1
      have hR1 : ConLecheX86.F2.Prove.F7.KRep T.V x.fe x1 σ1 := hrep1
      have hΦ1 : φ1 ≤ u.φ := hφ1
      have hwf : (T.I.store u.σ).WF := by rw [T.store_eq]; exact hwok.rep.1.wf
      have hlv : ((T.I.store u.σ).viewE? q.args[j]).isSome := by rw [T.store_eq]; exact halive
      have hrun : @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) q.args[j] u.σ =
          .ok (noccP (T.I.store u.σ) x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) q.args[j], u.σ) :=
        @nestOcc_run RState T.I u.σ hwf x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) q.args[j] hlv ha32
      have hpair : ((noccP (T.I.store u.σ) x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) q.args[j],
          u.σ) : Bool × RState) = (v, σ1) := by
        rw [hrun] at hM1; exact Except.ok.inj hM1
      have hσ1 : σ1 = u.σ := (congrArg Prod.snd hpair).symm
      subst hσ1
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrunH hk
      · xend
        exact Or.inr ⟨⟨GiveUp.reject, hregs.r14, hregs.r15, rfl, hregs.kept⟩, PosHocc80L.end_any' hm (by xent)⟩
      · rename_i _ hz0
        have hv0 := resB_false hr1 hz0
        subst hv0
        have hnone : HoccOK T x ⟨u.w, u.σ, x1, φ1, u.rt⟩ q (j + 1) := by
          refine ⟨hlt', fun a ha => ?_⟩
          rw [List.take_add_one] at ha
          rcases List.mem_append.1 ha with h1 | h2
          · exact hhocc.none a h1
          · rw [List.getElem?_eq_getElem hlt'] at h2
            simp only [Option.toList_some, List.mem_singleton] at h2
            subst h2
            exact hM1
        xcut (Cut.hocc ⟨u.w, u.σ, x1, φ1, u.rt⟩ q i nIdx (j + 1) fw)
        · refine ⟨⟨hregs.rsp, hregs.rbx, hregs.rbp, ?_, hregs.r13, hregs.r14, hregs.r15, rfl, hregs.kept⟩,
            ⟨hwok.run, hR1, IGeom.trans T hwok.geo (IGeom.of_kgeom T hG1), hwok.acc.of_geom hG1, hwok.ext,
              Nat.le_trans hΦ1 hwok.φle, ConLecheX86.F2.Prove.F7.KPadsKept.trans hwok.ext hext1 hwok.ext_pk hext1_pk, hwok.rtle, hwok.room, hwok.live, hwok.w32,
              hG1.2.2.1.trans hwok.env, hwok.occ⟩,
            ⟨hspok.argsRun, hspok.hdRun, hspok.notPi, hspok.hdLive, hspok.live, hspok.a32, hspok.len, hspok.bs,
              hspok.sp, hspok.room⟩, hhdf, hhole, hnone, hslot, hspslot, hnidx, hfix⟩
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr12]
          all_goals lia
        · refine SepProp.Satisfies.mono ?_ hm
          simp only [PosMem, PosRecs, NctxFix, SlotW, SpineBuf, memRegion_zero, emp_sepConj]
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          refine Entails.sepExists_right cw ?_
          simp only [sepConj_assoc, sepConj_pure_left_comm]
          refine Entails.pure_right hcw ?_
          rw [X86WP.Heap.WordList.words32_cell q.sp _ j hvl, ← hregs.rsp, h4j, ← hregs.rbx, ← hregs.rbp]
          xent
        · simp only [posMeas, lex, mW]; lia

end ConLecheX86.F2.Prove.F11.Nest.Pos
