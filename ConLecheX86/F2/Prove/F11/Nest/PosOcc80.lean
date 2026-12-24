import ConLecheX86.F2.Prove.F11.Nest.PosCuts
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F11.MentionsGo
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.Leaf.CtorResidModel
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F7.KArm
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.CrestForms
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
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

namespace ConLecheX86.F2.Prove.F11.Nest.PosOcc80R
open_if_ns ConLecheX86.Prove.F11.Nest.PosOcc80R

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

end ConLecheX86.F2.Prove.F11.Nest.PosOcc80R

namespace ConLecheX86.F2.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Pos

open_if_ns ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Pos
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.F11.G4.P1 (hsRO_eq u32l)
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]

omit [XHost] in
/-- A give-up leaves any heap. -/
theorem end_anyO80 {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- Weaken the assertion before stepping. -/
theorem wpS_ent80 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

omit [XHost] in
/-- `Ext` is transitive. -/
theorem ext_trans80 {a b c : Store} (h1 : a.Ext b) (h2 : b.Ext c) : a.Ext c :=
  ⟨fun h e he => h2.nodes h e (h1.nodes h e he), Nat.le_trans h1.top h2.top, h2.cap.trans h1.cap, h2.ctx.trans h1.ctx⟩

omit [XHost] in
/-- `IGeom` is transitive. -/
theorem igeom_trans80 {a b c : ConLecheX86.F2.Prove.F7.KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) :
    IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1,
    T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

omit [XHost] in
/-- The nine slot words own the 72 slot bytes. -/
theorem slot72_80 (a : BitVec 64) (ws : List (BitVec 64)) (h : ws.length = 9) : (a ↦₆₄* ws) ⊢ memRegion a 72 := by
  have h' := words64_region a ws (by rw [h]; decide)
  rw [h] at h'
  exact h'

omit [XHost] in
/-- Replace one piece of an assertion by what it entails (the piece found by `xent`, the rest a frame). -/
theorem ent_swap80 {P A B F G : SepProp} (h1 : P ⊢ A ∗ F) (h2 : A ⊢ B) (h3 : B ∗ F ⊢ G) : P ⊢ G :=
  SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) h3)

/-- **The NCTX folded back** out of its opened pieces (the witness `cw` and its facts), at the right end of an
entailment. -/
theorem nctx_fold80 {A B : SepProp} {C : BitVec 64} {ctx : NestCtx} {holes : List Handle} {cw : List (BitVec 64)}
    (hcw : cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
      ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
      (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
      cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK C 88)
    (h : A ⊢ B ∗ ((C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
      HsRO (cw.getD 4 0#64) ctx.params ∗ NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
      HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes)) :
    A ⊢ B ∗ NctxFix C ctx holes := by
  refine SepProp.entails_trans h (sepConj_mono_right ?_)
  rw [NctxFix]
  exact Entails.sepExists_right cw (Entails.pure_right hcw (entails_refl _))

theorem np_meets80 (nd g : Nat) {e : Int64} (h : (ConLecheX86.F2.Prove.F11.Nest.Pos.npCf T nd g).Meets 0 e) :
    (ibKWC T (npSig nd) (fun y : NPA => NsCells y.C y.ns)
      (fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
      (fun a => nestW T (fun y : NPA => y.ns) a ∧ a.a.fuel ≤ g)).Meets 0 e :=
  fun y R ra t hcall hargs hacc hstk => h y R ra t hcall ⟨⟨hargs.1, hargs.2.1⟩, hargs.2.2⟩ hacc hstk

omit [XHost] in
theorem intern_fits80 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hi : st.intern2 v = some (h, st')) :
    v.fits = true := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, -⟩ | ⟨-, hf, -⟩
  · have hn := (hwf.index v h).mp hidx
    simp only [Store.node?, Option.map_eq_some_iff] at hn
    obtain ⟨ent, he, rfl⟩ := hn
    exact hwf.fits h ent he
  · exact hf

omit [XHost] in
/-- An fvar models' maker made has an index below `2^32`. -/
theorem mkFVar_idx80 {d dom fv : Nat} {σ σ' : RState} (hwf : σ.store.WF)
    (h : ConLecheX86.Model.M3c.mkFVarHF2 d dom σ = .ok (fv, σ')) : d < 2 ^ 32 := by
  unfold ConLecheX86.Model.M3c.mkFVarHF2 at h
  obtain ⟨st', hi, -⟩ := ConLecheX86.Link.liftW_ok.mp h
  have := intern_fits80 hwf (ConLecheX86.Link.mkFVar2_ok hi).2
  simpa [Node.fits] using this

omit [XHost] in
/-- **The `Π` arm of `nestPosF2`**: the domain is free of members and holes,
the body is walked one binder in at `fuel`, `dep + 1`, `kb + 1`, abstracted back and rebuilt. -/
theorem nestPos_pi80 {σ : Type} [I : IndCtx σ] {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx}
    {fuel : Nat} {prog : List NestHole} {dep kb : Nat} {e w a b fv b2 nb nb2 r : Handle} {ns ns2 : NestState}
    {k : NestFieldKind} {s s1 s2 s3 s4 s5 s6 s7 : σ}
    (hw : whnf (σ := σ) mode fe checkFuel dep e s = .ok (w, s1))
    (hocc : nestOcc (σ := σ) ctx.names ctx.nP (ctx.hiAt prog.length) w s1 = .ok (true, s1))
    (hvw : (IndCtx.store s1).viewE? w = some (.forallE a b))
    (hdom : nestOcc (σ := σ) ctx.names ctx.nP (ctx.hiAt prog.length) a s1 = .ok (false, s2))
    (hfv : @internFVarEF2 σ I dep a s2 = .ok (fv, s3))
    (hin : @instantiate1FastF2 σ I coreWalkFuel b fv 0 s3 = .ok (b2, s4))
    (hrec : @nestPosF2 σ I mode fe ctx fuel prog (dep + 1) (kb + 1) b2 ns s4 = .ok ((k, nb, ns2), s5))
    (hab : @abstract1FastF2 σ I coreWalkFuel nb dep 0 s5 = .ok (nb2, s6))
    (hpi : @internForallEEF2 σ I a nb2 s6 = .ok (r, s7)) :
    @nestPosF2 σ I mode fe ctx (fuel + 1) prog dep kb e ns s = .ok ((k, r, ns2), s7) := by
  have htag : tagOf (σ := σ) w s1 = .ok (ConLecheX86.Prove.F11.Dread.tagE (.forallE a b), s1) :=
    ConLecheX86.Prove.F11.Dread.tagOf_run hvw
  have hvb : viewBind (σ := σ) w s1 = .ok (some (a, b), s1) :=
    ConLecheX86.Prove.F11.Dread.viewBind_run_pi hvw
  have htf : (ConLecheX86.Prove.F11.Dread.tagE (.forallE a b) == ETag.forallE) = true := rfl
  first
    | (rw [ConLecheX86.Model.Ind.nestPosF2.eq_def]; dsimp only)
    | rw [nestPosF2]
  simp only [bind, StateT.bind, Except.bind, hw, hocc, Bool.not_true, Bool.false_eq_true, ite_false,
    htag, htf, ite_true]
  simp only [bind, StateT.bind, Except.bind, hvb, hdom, Bool.false_eq_true, ite_false, hfv, hin, hrec, hab,
    hpi]
  rfl

set_option maxHeartbeats 4000000 in
/-- **`ib_nest_pos__occ`: the `Π` arm and the branch to the spine**. The recursive call is at `fuel - 1`, so
`hself` is used at a strictly smaller fuel index. -/
theorem r_occ80 {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack) (hns : nd + 112 ≤ cStackSlack)
    (hself : ∀ g, g < f → (ConLecheX86.F2.Prove.F11.Nest.Pos.npCf T nd g).Meets 0
      (Kraken.Labels.label! "ib_nest_pos"))
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hab : (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T c).Meets 0 (Kraken.Labels.label! "abs1"))
    (hpi : (ConLecheX86.F2.Prove.F11.G4.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((ConLecheX86.F2.Prove.F11.Nest.Pos.npCf T nd f).Outcome 0 x R ra t)
      (.occ u fw) := by
  xenter hk
  obtain ⟨hregs, hwok, hslot, hfix⟩ := hpre
  have hok : StoreImgOK2 u.σ.store u.x.img := hwok.rep.1
  obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.mp hwok.live
  have hw3 : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd u.w 3) u.x.img.us.length :=
    ConLecheX86.F2.Prove.F7.viewE_span hok hvw
  have hw32 : @LT.lt Nat instLTNat u.w (2 ^ 32) := hwok.w32
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hregs.r14]; exact hfix.S
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hregs.r15]; exact hfix.B
  have hB : RdOK x.B (4 * u.x.img.us.length) := hwok.acc.1.2.1
  have hrdB : RdOK s.regs.r15.toBitVec (4 * u.x.img.us.length) := by rw [h15]; exact hB
  have hr13 : s.regs.r13.toBitVec.toNat = u.w := hregs.r13
  have hj0 : s.regs.r13.toBitVec.toNat < u.x.img.us.length := by rw [hr13]; lia
  have hj1 : s.regs.r13.toBitVec.toNat + 1 < u.x.img.us.length := by rw [hr13]; lia
  have hj2 : s.regs.r13.toBitVec.toNat + 2 < u.x.img.us.length := by rw [hr13]; lia
  simp only [PosMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [show X86WP.Heap.pointsToWords32 x.B u.x.img.us =
    X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec u.x.img.us by rw [h15]]
  bv_hiddenK (xstep 3)
  all_goals bv_pruneK
  · have hne : (BitVec.setWidth 8 (u.x.img.us.getD s.regs.r13.toBitVec.toNat 0#32) == 7#8) = false := by
      assumption
    have hnp : ∀ a b : Handle, u.σ.store.viewE? u.w ≠ some (.forallE a b) := by
      intro a b hv
      have ht := ConLecheX86.F2.Prove.F7.viewE_tag8 hok hv
      have h7 : BitVec.setWidth 8 (u.x.img.us.getD u.w 0#32) = 7#8 := BitVec.eq_of_toNat_eq ht
      rw [hr13, h7] at hne
      exact absurd hne (by decide)
    xcut (Cut.app u ⟨0, [], 0, 0⟩ fw)
    · exact ⟨⟨hregs.rsp, hregs.rbx, hregs.rbp, hregs.r12, hregs.r13, hregs.r14, hregs.r15, hregs.df,
        hregs.kept⟩, hwok, hnp, hslot, hfix⟩
    · simp only [PosMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, memRegion_zero, emp_sepConj]
      rw [show X86WP.Heap.pointsToWords32 x.B u.x.img.us =
        X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec u.x.img.us by rw [h15]]
      xsep hm
    · simp only [posMeas, lex, mW]; lia
  · have h7 : BitVec.setWidth 8 (u.x.img.us.getD s.regs.r13.toBitVec.toNat 0#32) = 7#8 := by
      assumption
    rw [hr13] at h7
    have ht7 : ConLecheX86.Prove.Store.tagOf (.e vw) = 7 := by
      have ht := ConLecheX86.F2.Prove.F7.viewE_tag8 hok hvw
      have h7' : (BitVec.setWidth 8 (u.x.img.us.getD u.w 0#32)).toNat = 7 := by rw [h7]; rfl
      exact ht.symm.trans h7'
    obtain ⟨a, b, rfl⟩ : ∃ a b, vw = .forallE a b := by
      cases vw <;> simp only [ConLecheX86.Prove.Store.tagOf] at ht7 <;> first | exact ⟨_, _, rfl⟩ | lia
    have hfa : u.x.img.us.getD (u.w + 1) 0#32 = BitVec.ofNat 32 a :=
      (ConLecheX86.F2.Prove.F11.viewE_fields hok.arena hvw).1
    obtain ⟨hal, hbl, ha3, hb3⟩ := echild2 hok.wf hvw (Or.inr (Or.inr rfl))
    have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
      have hn := hfix.need; have hc' := hfix.ndc; lia
    obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hfix.area.guard h104
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec by rw [hregs.rbp]] at hsr hsw
    rw [show memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat) =
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) by rw [hregs.rsp]]
    simp only [SlotW, ← hregs.rbp]
    simp only [PosRecs, NctxFix]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine wpS_sepExists fun cw => wpS_pureL fun hcw => ?_
    have hrdC : RdOK s.regs.rbx.toBitVec 88 := by rw [hregs.rbx]; exact hcw.2.2.2.2.2.2.2.2.2.2.2.2
    rw [← hregs.rbx]
    have hfwl : fw.length = 9 := hslot.len
    have ha32 : a < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right a 3) ha3) hw32
    have hb32 : b < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right b 3) hb3) hw32
    have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 := hregs.rsp
    have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
      rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hal8 := hfix.al
    have hneed0 := hfix.need
    have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := hfix.area.below (n := 112) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    xrunH hk
    rw [h15]
    xcallK2 hno with (⟨x.S, x.B, x.fe, u.x, u.σ, u.φ, false, x.lo, x.lim,
        ⟨cw.getD 1 0#64, x.a.ctx.names, x.a.ctx.nP, x.a.ctx.hiAt x.a.prog.length, a⟩⟩ :
        ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.NestN.NOA) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      xent
    case h14 => rw [hregs.r14]; exact hfix.S
    case h15 => rw [hregs.r15]; exact hfix.B
    case hregs =>
      refine ⟨rfl, ?_, ?_, ?_, ?_, hal, Nat.lt_trans hfix.k32 (by decide)⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat = x.a.ctx.names.length
        rw [← hcw.2.1]
        simp only [lo32, BitVec.toNat_setWidth, BitVec.ushiftRight_zero]
        lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = x.a.ctx.nP
        rw [← hcw.2.2.1]
        simp only [hi32, BitVec.toNat_setWidth]
        lia
      · exact hslot.hi
      · show (BitVec.setWidth 64 (u.x.img.us.getD (s.regs.r13.toBitVec.toNat + 1) 0#32)).toNat = a
        rw [hr13]; exact ConLecheX86.Prove.Store.unit_val hfa ha32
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
      refine Runs.done (Or.inl (ibKWC.out_end_of T (sig := npSig nd) (wpre := fun y => NsCells y.C y.ns)
        (w := nestW T (·.ns))
        (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
        hg' ?_ ?_ hregs.kept ?_))
      · rw [callEntry_r14]; exact hregs.r14
      · rw [callEntry_r15]; exact hregs.r15
      · exact end_anyO80 hm' (by xent)
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hr1 : s1.regs.rax.toBitVec.toNat = v.toNat := hres1
      have hM1 : @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) a u.σ =
          .ok (v, σ1) := hm1
      have hG1 : ConLecheX86.F2.Prove.F7.KGeom T.V u.x x1 := hgeo1
      have hR1 : ConLecheX86.F2.Prove.F7.KRep T.V x.fe x1 σ1 := hrep1
      have hX1 : u.σ.store.Ext σ1.store := hext1
      have hX1_pk := hext1_pk
      have hΦ1 : φ1 ≤ u.φ := hφ1
      bv_hiddenK (xstep 3)
      all_goals bv_pruneK
      · xend
        exact Or.inr ⟨⟨GiveUp.reject, hregs.r14, hregs.r15, rfl, hregs.kept⟩,
          end_anyO80 hm (by simp only [ConLecheX86.F2.Prove.F7.KAt]; xent)⟩
      · rename_i _ hz0
        have hv0 := resB_false hr1 hz0
        subst hv0
        have hok1 : StoreImgOK2 σ1.store x1.img := hR1.1
        have hvw1 : σ1.store.viewE? u.w = some (.forallE a b) := hX1.viewE? hvw
        have hfa1 : x1.img.us.getD (u.w + 1) 0#32 = BitVec.ofNat 32 a :=
          (ConLecheX86.F2.Prove.F11.viewE_fields hok1.arena hvw1).1
        have hw31 : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd u.w 3) x1.img.us.length :=
          ConLecheX86.F2.Prove.F7.viewE_span hok1 hvw1
        have hj11 : s.regs.r13.toBitVec.toNat + 1 < x1.img.us.length := by rw [hr13]; lia
        have hacc1 : ConLecheX86.F2.Prove.F7.KAcc T.V x.S x.B x1 := hwok.acc.of_geom hG1
        have hrdB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
          rw [h15]; exact hacc1.1.2.1
        refine wpS_ent80 (P' := (ConLecheX86.F2.Prove.F7.KCells T.V x.S x.B x1 ∗ KnotWords x.S x.lim φ1 false ∗
            memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
            IbRoom x.S x.rb u.rt x.rl ∗ RoomBytes x.rt (u.rt.toNat - x.rt.toNat) ∗ ProgRO x.a.P x.a.prog ∗
            NsCells x.a.C x.a.ns ∗ (s.regs.rbp.toBitVec ↦₆₄* fw) ∗ SavedW t ∗ R) ∗ NctxFix x.a.C x.a.ctx x.a.nh) ?_ ?_
        · refine nctx_fold80 hcw ?_
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          rw [hregs.rbx]
          xent
        simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [show X86WP.Heap.pointsToWords32 x.B x1.img.us =
          X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us by rw [h15]]
        xrunH hk
        rw [h15]
        xcallK2 hfv with (⟨x.S, x.B, x.fe, x1, σ1, φ1, false, x.lo, x.lim, ⟨x.a.dep, a⟩⟩ :
            ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F7.NH) (frame := F2)
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          xent
        case h14 => rw [hregs.r14]; exact hfix.S
        case h15 => rw [hregs.r15]; exact hfix.B
        case hregs =>
          refine ⟨?_, ?_, LiveE.ext hX1 hal⟩
          · show s.regs.r12.toBitVec.toNat = x.a.dep
            rw [hregs.r12, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hfix.dep64
          · show (BitVec.setWidth 64 (x1.img.us.getD (s.regs.r13.toBitVec.toNat + 1) 0#32)).toNat = a
            rw [hr13]; exact ConLecheX86.Prove.Store.unit_val hfa1 ha32
        case hrep => exact hR1
        case hn => exact Nat.le_trans (Nat.le_trans hΦ1 hwok.φle) hfix.top
        case htop => exact Nat.le_trans (Nat.le_trans hΦ1 hwok.φle) hfix.top
        case hlo => exact hfix.slack
        case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hacc1
        case hxacc => trivial
        case harea => exact harea8
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => first | rfl | exact hregs.df
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ibKWC.out_end_of T (sig := npSig nd) (wpre := fun y => NsCells y.C y.ns)
            (w := nestW T (·.ns))
            (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
            hg' ?_ ?_ hregs.kept ?_))
          · rw [callEntry_r14]; exact hregs.r14
          · rw [callEntry_r15]; exact hregs.r15
          · exact end_anyO80 hm' (by xent)
        case hret =>
          intro s2 fv σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          have hM2 : @internFVarEF2 RState T.I x.a.dep a σ1 = .ok (fv, σ2) := hm2
          have hG2 : ConLecheX86.F2.Prove.F7.KGeom T.V x1 x2 := hgeo2
          have hR2 : ConLecheX86.F2.Prove.F7.KRep T.V x.fe x2 σ2 := hrep2
          have hX2 : σ1.store.Ext σ2.store := hext2
          have hX2_pk := hext2_pk
          have hΦ2 : φ2 ≤ φ1 := hφ2
          have hra2 : s2.regs.rax.toBitVec.toNat = fv := hres2.1
          have hfvl : LiveE σ2.store fv := hres2.2
          have hok2 : StoreImgOK2 σ2.store x2.img := hR2.1
          have hvw2 : σ2.store.viewE? u.w = some (.forallE a b) := hX2.viewE? hvw1
          have hfb2 : x2.img.us.getD (u.w + 2) 0#32 = BitVec.ofNat 32 b :=
            (ConLecheX86.F2.Prove.F11.viewE_fields hok2.arena hvw2).2
          have hacc2 : ConLecheX86.F2.Prove.F7.KAcc T.V x.S x.B x2 := hacc1.of_geom hG2
          have hrdB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
            rw [h15]; exact hacc2.1.2.1
          have hw32' : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd u.w 3) x2.img.us.length :=
            ConLecheX86.F2.Prove.F7.viewE_span hok2 hvw2
          have hj22 : s.regs.r13.toBitVec.toNat + 2 < x2.img.us.length := by rw [hr13]; lia
          have hfv32 : fv < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok2.wf2 hfvl
          have hdep32 : x.a.dep < 2 ^ 32 := by
            have h' := hM2
            rw [ConLecheX86.F2.Prove.F11.Crest.tier_internFVarE T] at h'
            exact mkFVar_idx80 hok1.wf h'
          simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [show X86WP.Heap.pointsToWords32 x.B x2.img.us =
            X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x2.img.us by rw [h15]]
          xrunH hk
          rw [h15]
          xcallK2 hi1 with (⟨x.S, x.B, x.fe, x2, σ2, φ2, false, x.lo, x.lim, ⟨b, fv, 0⟩⟩ :
              ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F7.HHN) (frame := F3)
          case hmem =>
            simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
            xent
          case h14 => rw [hregs.r14]; exact hfix.S
          case h15 => rw [hregs.r15]; exact hfix.B
          case hregs =>
            refine ⟨?_, ?_, ?_, LiveE.ext (ext_trans80 hX1 hX2) hbl, hfvl⟩
            · show (BitVec.setWidth 64 (x2.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = b
              rw [hr13]; exact ConLecheX86.Prove.Store.unit_val hfb2 hb32
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = fv
              have h32 : @LT.lt Nat instLTNat fv (2 ^ 32) := hfv32
              simp only [BitVec.toNat_setWidth, hra2]; lia
            · first | rfl | simp
          case hrep => exact hR2
          case hn => exact Nat.le_trans (Nat.le_trans (Nat.le_trans hΦ2 hΦ1) hwok.φle) hfix.top
          case htop => exact Nat.le_trans (Nat.le_trans (Nat.le_trans hΦ2 hΦ1) hwok.φle) hfix.top
          case hlo => exact hfix.slack
          case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hacc => exact hacc2
          case hxacc => trivial
          case harea => exact harea8
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf => first | rfl | exact hregs.df
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ibKWC.out_end_of T (sig := npSig nd) (wpre := fun y => NsCells y.C y.ns)
              (w := nestW T (·.ns))
              (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
              hg' ?_ ?_ hregs.kept ?_))
            · rw [callEntry_r14]; exact hregs.r14
            · rw [callEntry_r15]; exact hregs.r15
            · exact end_anyO80 hm' (by xent)
          case hret =>
            intro s3 b2 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            have hM3 : @instantiate1FastF2 RState T.I coreWalkFuel b fv 0 σ2 = .ok (b2, σ3) := hm3
            have hG3 : ConLecheX86.F2.Prove.F7.KGeom T.V x2 x3 := hgeo3
            have hR3 : ConLecheX86.F2.Prove.F7.KRep T.V x.fe x3 σ3 := hrep3
            have hX3 : σ2.store.Ext σ3.store := hext3
            have hX3_pk := hext3_pk
            have hΦ3 : φ3 ≤ φ2 := hφ3
            have hra3 : s3.regs.rax.toBitVec.toNat = b2 := hres3.1
            have hb2l : LiveE σ3.store b2 := hres3.2
            have hok3 : StoreImgOK2 σ3.store x3.img := hR3.1
            have hb232 : b2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok3.wf2 hb2l
            have hacc3 : ConLecheX86.F2.Prove.F7.KAcc T.V x.S x.B x3 := hacc2.of_geom hG3
            have hfu := hslot.fuel
            have hfuf := hfix.fuel
            have hkbf := hfix.kbf
            have hguard := hfix.guard
            have hslack := hfix.slack
            simp only [ConLecheX86.F2.Prove.F7.KAt]
            xrunH hk
            refine wpS_callKWC T (F := ?F4) (by xtgt)
              (np_meets80 T nd (fw.getD 0 0#64).toNat (hself _ (by lia)))
              (⟨x.S, x.B, x.fe, x3, σ3, φ3, x.lo, x.lim, x.rb, u.rt, x.rl,
                ⟨x.a.mode, x.a.C, x.a.ctx, x.a.nh, x.a.P, x.a.prog, (fw.getD 0 0#64).toNat, x.a.dep + 1,
                  x.a.kb + 1, b2, x.a.ns⟩⟩ : IArgs T NPA)
              ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
              ?hret ?hend
            case hmem => delta IAt npSig; dsimp only; xent
            case h14 => rw [hregs.r14]; exact hfix.S
            case h15 => rw [hregs.r15]; exact hfix.B
            case hrep => exact hR3
            case htop =>
              exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans hΦ3 hΦ2) hΦ1) hwok.φle) hfix.top
            case hlo => exact hfix.slack
            case hroom => exact hwok.room
            case hacc => exact hacc3
            case hxacc => exact hfix.nsacc
            case hdf => first | rfl | exact hregs.df
            case hregs =>
              have hX03 : x.σ.store.Ext σ3.store :=
                ext_trans80 hwok.ext (ext_trans80 hX1 (ext_trans80 hX2 hX3))
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hb2l, ?_, hfix.hbnd, Replace.FvMapOK.mono hX03 hfix.fvm,
                Leaf.LiveL.ext hX03 hfix.srt⟩
              · exact hregs.rbx
              · rfl
              · exact hslot.prog
              · show (s.regs.r12.toBitVec + 1#64).toNat = x.a.dep + 1
                rw [hregs.r12]
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                lia
              · show (fw.getD 1 0#64 + 1#64).toNat = x.a.kb + 1
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hslot.kb]
                lia
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = b2
                have h32 : @LT.lt Nat instLTNat b2 (2 ^ 32) := hb232
                simp only [BitVec.toNat_setWidth, hra3]
                lia
              · show x.a.kb + 1 + (fw.getD 0 0#64).toNat < 2 ^ 64
                lia
            case hneed =>
              show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
              lia
            case hw => exact ⟨⟨hfix.nw.1, Nat.le_trans hfix.nw.2 hwok.rtle⟩, Nat.le_refl _⟩
            case hracc =>
              refine ⟨hfix.racc.1, hfix.racc.2.1, hfix.racc.2.2.1, WrOK.within hfix.racc.2.2.2 ?_⟩
              have h1 := hwok.room.le1; have h2 := hwok.room.le2
              have h3 := hfix.room0.le1; have h4 := hfix.room0.le2
              have h5 := hwok.rtle
              ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            case harea => exact harea8
            case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl (ibKWC.out_end_of T (sig := npSig nd) (wpre := fun y => NsCells y.C y.ns)
                (w := nestW T (·.ns))
                (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
                hg' ?_ ?_ hregs.kept ?_))
              · rw [callEntry_r14]; exact hregs.r14
              · rw [callEntry_r15]; exact hregs.r15
              · exact end_anyO80 hm' (by xent)
            case hret =>
              intro s4 v4 σ4 x4 φ4 rt4 hm4 hres4 hrep4 hgeo4 hacc4 hext4 hφ4 hext4_pk hrt4 hroom4 henv4
              obtain ⟨k4, nb4, ns4⟩ := v4
              have hM4 : @nestPosF2 RState T.I x.a.mode x.fe x.a.ctx (fw.getD 0 0#64).toNat x.a.prog
                  (x.a.dep + 1) (x.a.kb + 1) b2 x.a.ns σ3 = .ok ((k4, nb4, ns4), σ4) := hm4
              have hR4 : ConLecheX86.F2.Prove.F7.KRep T.V x.fe x4 σ4 := hrep4
              have hG4 : IGeom T x3 x4 := hgeo4
              have hA4 : ConLecheX86.F2.Prove.F7.KAcc T.V x.S x.B x4 := hacc4
              have hX4 : σ3.store.Ext σ4.store := hext4
              have hX4_pk := hext4_pk
              have hΦ4 : φ4 ≤ φ3 := hφ4
              have hrt4' : u.rt.toNat ≤ rt4.toNat := hrt4
              have hroom4' : IbRoomOK x.rb rt4 x.rl := hroom4
              have hra4 : s4.regs.rax.toBitVec.toNat = nkCode k4 := hres4.1
              have hrd4 : s4.regs.rdx.toBitVec.toNat = nb4 := hres4.2.1
              have hnbl : LiveE σ4.store nb4 := hres4.2.2
              have hok4 : StoreImgOK2 σ4.store x4.img := hR4.1
              have hnb32 : nb4 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok4.wf2 hnbl
              have hlen9 : fw.length = 9 := hslot.len
              delta IAt npSig
              dsimp only
              simp only [sepConj_assoc]
              simp only [sepConj_pure_left_comm]
              refine wpS_pureL fun hnsr => ?_
              xrunH hk
              xcallK2 hab with (⟨x.S, x.B, x.fe, x4, σ4, φ4, false, x.lo, x.lim, ⟨nb4, x.a.dep⟩⟩ :
                  ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F7.HD) (frame := F5)
              case hmem =>
                simp only [ConLecheX86.F2.Prove.F7.KAt]
                xent
              case h14 => rw [hregs.r14]; exact hfix.S
              case h15 => rw [hregs.r15]; exact hfix.B
              case hregs =>
                refine ⟨?_, ?_, ?_, hnbl⟩
                · show (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rdx.toBitVec)).toNat = nb4
                  have h32 : @LT.lt Nat instLTNat nb4 (2 ^ 32) := hnb32
                  simp only [BitVec.toNat_setWidth, hrd4]
                  lia
                · show s.regs.r12.toBitVec.toNat = x.a.dep
                  rw [hregs.r12, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hfix.dep64
                · first | rfl | simp
              case hrep => exact hR4
              case hn => exact Nat.le_trans (show φ4 ≤ x.φ by have := hwok.φle; lia) hfix.top
              case htop => exact Nat.le_trans (show φ4 ≤ x.φ by have := hwok.φle; lia) hfix.top
              case hlo => exact hfix.slack
              case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
              case hacc => exact hA4
              case hxacc => trivial
              case harea => exact harea8
              case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
              case hdf => first | rfl | exact hregs.df
              case hend =>
                intro ra' a' s' hg' hm'
                refine Runs.done (Or.inl (ibKWC.out_end_of T (sig := npSig nd)
                  (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns))
                  (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
                  hg' ?_ ?_ hregs.kept ?_))
                · rw [callEntry_r14]; exact hregs.r14
                · rw [callEntry_r15]; exact hregs.r15
                · exact end_anyO80 hm' (by xent)
              case hret =>
                intro s5 nb2 σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
                have hM5 : @abstract1FastF2 RState T.I coreWalkFuel nb4 x.a.dep 0 σ4 = .ok (nb2, σ5) := hm5
                have hG5 : ConLecheX86.F2.Prove.F7.KGeom T.V x4 x5 := hgeo5
                have hR5 : ConLecheX86.F2.Prove.F7.KRep T.V x.fe x5 σ5 := hrep5
                have hX5 : σ4.store.Ext σ5.store := hext5
                have hX5_pk := hext5_pk
                have hΦ5 : φ5 ≤ φ4 := hφ5
                have hra5 : s5.regs.rax.toBitVec.toNat = nb2 := hres5.1
                have hnb2l : LiveE σ5.store nb2 := hres5.2
                have hok5 : StoreImgOK2 σ5.store x5.img := hR5.1
                have hnb232 : nb2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok5.wf2 hnb2l
                have hacc5 : ConLecheX86.F2.Prove.F7.KAcc T.V x.S x.B x5 := hA4.of_geom hG5
                have hX15 : u.σ.store.Ext σ5.store :=
                  ext_trans80 (ext_trans80 (ext_trans80 (ext_trans80 hX1 hX2) hX3) hX4) hX5
                have hvw5 : σ5.store.viewE? u.w = some (.forallE a b) := hX15.viewE? hvw
                have hfa5 : x5.img.us.getD (u.w + 1) 0#32 = BitVec.ofNat 32 a :=
                  (ConLecheX86.F2.Prove.F11.viewE_fields hok5.arena hvw5).1
                have hrdB5 : RdOK s.regs.r15.toBitVec (4 * x5.img.us.length) := by
                  rw [h15]; exact hacc5.1.2.1
                have hw35 : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd u.w 3) x5.img.us.length :=
                  ConLecheX86.F2.Prove.F7.viewE_span hok5 hvw5
                have hj15 : s.regs.r13.toBitVec.toNat + 1 < x5.img.us.length := by rw [hr13]; lia
                simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
                rw [show X86WP.Heap.pointsToWords32 x.B x5.img.us =
                  X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x5.img.us by rw [h15]]
                xrunH hk
                rw [h15]
                xcallK2 hpi with (⟨x.S, x.B, x.fe, x5, σ5, φ5, false, x.lo, x.lim, ⟨a, nb2⟩⟩ :
                    ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F7.HH) (frame := F6)
                case hmem =>
                  simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
                  xent
                case h14 => rw [hregs.r14]; exact hfix.S
                case h15 => rw [hregs.r15]; exact hfix.B
                case hregs =>
                  refine ⟨?_, ?_, LiveE.ext hX15 hal, hnb2l⟩
                  · show (BitVec.setWidth 64 (x5.img.us.getD (s.regs.r13.toBitVec.toNat + 1) 0#32)).toNat = a
                    rw [hr13]; exact ConLecheX86.Prove.Store.unit_val hfa5 ha32
                  · show (BitVec.setWidth 64 (BitVec.setWidth 32 s5.regs.rax.toBitVec)).toNat = nb2
                    have h32 : @LT.lt Nat instLTNat nb2 (2 ^ 32) := hnb232
                    simp only [BitVec.toNat_setWidth, hra5]
                    lia
                case hrep => exact hR5
                case hn => exact Nat.le_trans (show φ5 ≤ x.φ by have := hwok.φle; lia) hfix.top
                case htop => exact Nat.le_trans (show φ5 ≤ x.φ by have := hwok.φle; lia) hfix.top
                case hlo => exact hfix.slack
                case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
                case hacc => exact hacc5
                case hxacc => trivial
                case harea => exact harea8
                case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
                case hdf => first | rfl | exact hregs.df
                case hend =>
                  intro ra' a' s' hg' hm'
                  refine Runs.done (Or.inl (ibKWC.out_end_of T (sig := npSig nd)
                    (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns))
                    (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
                    hg' ?_ ?_ hregs.kept ?_))
                  · rw [callEntry_r14]; exact hregs.r14
                  · rw [callEntry_r15]; exact hregs.r15
                  · exact end_anyO80 hm' (by xent)
                case hret =>
                  intro s6 r σ6 x6 φ6 hm6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
                  have hM6 : @internForallEEF2 RState T.I a nb2 σ5 = .ok (r, σ6) := hm6
                  have hG6 : ConLecheX86.F2.Prove.F7.KGeom T.V x5 x6 := hgeo6
                  have hR6 : ConLecheX86.F2.Prove.F7.KRep T.V x.fe x6 σ6 := hrep6
                  have hX6 : σ5.store.Ext σ6.store := hext6
                  have hX6_pk := hext6_pk
                  have hΦ6 : φ6 ≤ φ5 := hφ6
                  have hra6 : s6.regs.rax.toBitVec.toNat = r := hres6.1
                  have hrl : LiveE σ6.store r := hres6.2
                  have hok6 : StoreImgOK2 σ6.store x6.img := hR6.1
                  have hr32 : r < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok6.wf2 hrl
                  have hacc6 : ConLecheX86.F2.Prove.F7.KAcc T.V x.S x.B x6 := hacc5.of_geom hG6
                  have hbp : s.regs.rbp.toBitVec = s.regs.rsp.toBitVec := hregs.rbp.trans hsp.symm
                  simp only [ConLecheX86.F2.Prove.F7.KAt]
                  xrunH hk
                  xcut (Cut.ret (k4, r, ns4) σ6 x6 φ6 rt4)
                  · refine ⟨⟨?_, ?_, hregs.rbp, hregs.r14, hregs.r15, rfl, hregs.kept⟩, ?_, hfix⟩
                    · first
                        | (simp only [List.getD_eq_getElem?_getD,
                            List.getElem?_set_self (show 5 < fw.length by lia), Option.getD_some]
                           exact hra4)
                        | (simp [List.getD_eq_getElem?_getD, hlen9]; exact hra4)
                    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s6.regs.rax.toBitVec)).toNat = r
                      have h32 : @LT.lt Nat instLTNat r (2 ^ 32) := hr32
                      simp only [BitVec.toNat_setWidth, hra6]
                      lia
                    · exact
                        { run := by
                            rw [← hfu]
                            exact nestPos_pi80 (I := T.I) hwok.run hwok.occ (by rw [T.store_eq]; exact hvw)
                              hM1 hM2 hM3 hM4 hM5 hM6
                          rep := hR6
                          geo := igeom_trans80 T (igeom_trans80 T (igeom_trans80 T (igeom_trans80 T
                            (igeom_trans80 T (igeom_trans80 T hwok.geo (IGeom.of_kgeom T hG1))
                              (IGeom.of_kgeom T hG2)) (IGeom.of_kgeom T hG3)) hG4) (IGeom.of_kgeom T hG5))
                            (IGeom.of_kgeom T hG6)
                          acc := hacc6
                          ext := ext_trans80 hwok.ext (ext_trans80 hX15 hX6)
                          ext_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hwok.ext (ext_trans80 hX15 hX6)
                            hwok.ext_pk
                            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX15 hX6
                              (ConLecheX86.F2.Prove.F7.KPadsKept.trans
                                (ext_trans80 (ext_trans80 (ext_trans80 hX1 hX2) hX3) hX4) hX5
                                (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ext_trans80 (ext_trans80 hX1 hX2) hX3) hX4
                                  (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ext_trans80 hX1 hX2) hX3
                                    (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX2 hX1_pk hX2_pk) hX3_pk)
                                  hX4_pk)
                                hX5_pk)
                              hX6_pk)
                          φle := show φ6 ≤ x.φ by have := hwok.φle; lia
                          rtle := Nat.le_trans hwok.rtle hrt4'
                          room := hroom4'
                          live := hrl
                          nsroom := hnsr
                          env := hG6.2.2.1.trans (hG5.2.2.1.trans (henv4.trans (hG3.2.2.1.trans
                            (hG2.2.2.1.trans (hG1.2.2.1.trans hwok.env))))) }
                  ·
                    have hjoin : RoomBytes x.rt (u.rt.toNat - x.rt.toNat) ∗ nsOutR x.a.C ns4 u.rt rt4 ⊢
                        nsOutR x.a.C ns4 x.rt rt4 := nsOutR_join_left hwok.rtle hrt4'
                    have hm' := SepProp.Satisfies.mono (sepConj_mono_left hjoin)
                      (SepProp.Satisfies.mono (show _ ⊢ (RoomBytes x.rt (u.rt.toNat - x.rt.toNat) ∗
                        nsOutR x.a.C ns4 u.rt rt4) ∗ _ by xent) hm)
                    clear hm
                    refine SepProp.Satisfies.mono ?_ hm'
                    simp only [RetMem, memRegion_zero, emp_sepConj]
                    rw [← hsp]
                    refine ent_swap80 (A := s.regs.rbp.toBitVec ↦₆₄* fw.set 5 s4.regs.rax.toBitVec)
                      (by xent) (slot72_80 _ _ (by rw [List.length_set]; exact hlen9)) ?_
                    rw [hbp]
                    xent
                  · simp only [posMeas, lex, mW]; lia

end ConLecheX86.F2.Prove.F11.Nest.Pos
