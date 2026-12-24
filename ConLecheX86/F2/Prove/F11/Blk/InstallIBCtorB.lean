import ConLecheX86.F2.Prove.F11.Blk.InstallIBMem
import ConLecheX86.F2.Prove.F11.Blk.InstallIBModel
import ConLecheX86.F2.Prove.F11.Blk.InstallIBFrame
import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F11.Blk.InstallIBCtorB
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

open ConLecheX86.F2.Store.Given (wpS_frame)
namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

/-! ## Helpers -/

/-- The KRep of the view after the pushes gives every pushed constant's CREC on the overlay. -/
theorem cgb_recs_of_rep [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
    {hI : I = indCtxK K I.checkConstantVal false}
    {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)} {cs : List CInfoH} {fe : EnvV}
    {x : KImg (envTier W K I hI hN).V} {σ : RState}
    (h : KRep (envTier W K I hI hN).V (EnvV.pushAll cs fe) x σ) :
    ∃ recs : List (BitVec 64), recs.length = cs.length ∧
      ∀ j (h1 : j < recs.length) (h2 : j < cs.length), CR0 x.env recs[j] cs[j] := by
  have hr : F2.Prove.Env.EnvRep σ.store (EnvV.pushAll cs fe) x.img x.env := h.2.2.1.rep
  refine ⟨(List.range cs.length).map fun j => (x.env : ConLecheX86.Prove.Env.EnvImg).rb +
      BitVec.ofNat 64 (8 * ConLecheX86.Prove.Env.entOff x.env (fe.ovl.length + j)), by simp, ?_⟩
  intro j h1 h2
  refine ⟨ConLecheX86.Prove.Env.entOff x.env (fe.ovl.length + j), by simp, hr.ovl _ _ ?_⟩
  rw [ConLecheX86.Prove.F11.Blk.IIns.cgb_pushAll_ovl, List.reverse_append, List.reverse_reverse,
    List.getElem?_append_right (by simp)]
  simp [h2]

section CallX0

variable (T : TierI) [XHost]

/-- **The call rule of an `ibXC` form whose entry facts are strengthened by `X`** (`G2.wpS_callIX` with one more
argument fact `hX`; the area-0 maker's `cm0` is of this shape, `X a := Area0Facts a.x.env a.a.b`). -/
theorem cgb_callX0 {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ} {xpost : IArgs T β → γ → MachineData → KImg T.V → Prop}
    {X : IArgs T β → Prop}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : ({ ibXC T sig m xpost with
      args := fun a t => (ibXC T sig m xpost).args a t ∧ X a } : Contract (IArgs T β)).Meets 0 f)
    (y : IArgs T β) (hX : X y)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (sig.xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      m y.a y.fe y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      KRep T.V (sig.view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl → xpost y v (afterCall s s').noMem x' →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt' (sig.xcells y.a ∗ sig.out y.a v (afterCall s s').noMem y.rt rt')
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗ sig.xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [IAt]
    rw [hsplit]
    xent
  · refine ⟨⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩, hX⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; lia
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    dsimp only at hh1
    delta ConLecheX86.F2.Prove.F11.G2.ibXC at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hext_pk, hrt, hroom'⟩, hx⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hext_pk hrt hroom' hx mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

end CallX0

/-! ## The region -/

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

set_option maxHeartbeats 8000000 in
theorem r_ctorB {k : Nat} (hk : XInfixAt code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd nc : Nat) (hnc : 112 + nc ≤ nd)
    (hCM : (crecMakeGIC W K I hI hN nc).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hOP : (ovlPushICN (envTier W K I hI hN) CR0 nc).Meets 0 (Kraken.Labels.label! "ovl_push"))
    (a : IArgs (envTier W K I hI hN) InA) (F : SepProp) (ra : Int64) (t : MachineData)
    (dl : BitVec 64) (isRec : Bool) (mi ci : Nat) (mg : Mid (envTier W K I hI hN)) :
    (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Region
      ((installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t) (.ctor dl isRec mi ci mg) := by
  xenter hk
  have hEnd : ∀ (t' st : MachineData) (pc : Int64),
      ConLecheX86.Prove.Exit.GiveUpAt t' pc st → t'.regs.r14 = t.regs.r14 →
      t'.regs.r15 = t.regs.r15 → Kept t t' → (st.dmem ⊨ anyHeap ∗ F) →
      (installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t ⟨st, pc⟩ :=
    fun _ _ _ h h4 h5 hkk hmm => installIC.out_end_of _ h h4 h5 hkk hmm
  obtain ⟨hregs, hok, hbnd, hr13, hmik, hcik, hr12, ⟨hdr0, hsh0, hrbp, hSNC, hSNR⟩, hfs⟩ := hpre
  obtain ⟨htsp, hbx, h14, h15, hS, hB, hdf, hkept, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := hregs
  obtain ⟨-, -, ⟨⟨hdi, -, hslive⟩, -, -, -, -, -, -, hbtop, -, -, -⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨hka0, hra, ⟨hroa, hbacc, hqacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  obtain ⟨hd0, hd1, htl, hts, hTQ, hcsl, hrep, hgeo, hka, hext, hφ, hext_pk, hdlrt, hmrt, hrtle, hroom, hrecs, hwr,
    hdesc, hfire⟩ := id hok
  refine X86WP.wpS_conseq (M' := fun mm => ∃ (c2 : BitVec 64) (hdr : List (BitVec 64)) (e : List (BitVec 64)),
      (ShapeAt a.a.R a.a.b a.a.pa a.a.p (fun h => h = hdr) ∧ InRO a.a.R (MsAddr hdr mi) e ∧ e.length = 5) ∧
      (∀ e1, InRO a.a.R (MsAddr hdr mi) e1 → e1.length = 5 → e1.getD 2 0#64 = e.getD 2 0#64) ∧
      SepProp.Satisfies (MidMem (envTier W K I hI hN) a F ra t s.regs.rsp.toBitVec
        (ConLecheX86.Prove.F11.Blk.IIns.slotsInd isRec dl (BitVec.ofNat 64 (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - ci)) (CsAddr hdr e ci) c2) dl mg) mm) ?_ ?_
  · intro mm hmm
    obtain ⟨c2, hdr, e, hφe, hA⟩ := ConLecheX86.Prove.F11.Blk.IIns.cgb_sat_ex3p hmm
    obtain ⟨Fr, hro⟩ : ∃ Fr : SepProp, mm ⊨ ROCells a.a.R ∗ Fr :=
      ⟨_, Satisfies.mono (by delta MidMem; xent) hA⟩
    exact ⟨c2, hdr, e, hφe, fun e1 he1 hl1 => ConLecheX86.Prove.F11.Blk.IIns.cgb_ro_agree he1 hφe.2.1 (by lia) (by lia) hro, hA⟩
  refine X86WP.wpS_exists fun c2 => X86WP.wpS_exists fun hdr1 => X86WP.wpS_exists fun e => ?_
  refine ConLecheX86.Prove.F11.Blk.IIns.cgb_wpS_pure fun ⟨hsh1, hmsIn, helen⟩ => ConLecheX86.Prove.F11.Blk.IIns.cgb_wpS_pure fun hagr => ?_
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsw : WrOK a.lo (t.regs.rsp.toBitVec.toNat + 8 - a.lo.toNat) := harea.2.2
  have hlo2 : a.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := harea.1
  have hwrap : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64 := harea.2.1
  have hrsplt := s.regs.rsp.toBitVec.isLt
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    lia
  obtain ⟨fs, σ0, σf, hir, hft, hcs, hσf⟩ := hfs
  have hfsl : fs.length = a.a.p.k := ConLecheX86.Prove.F11.Blk.IIns.cgb_formers_len hft (Nat.le_refl _)
  have hgl : (ConLecheX86.Prove.F11.Blk.IIns.groupTake a.a.p mi ci).length = ci := ConLecheX86.Prove.F11.Blk.IIns.cgb_groupTake_len a.a.p hcik
  have hcb := ConLecheX86.Prove.F11.Blk.IIns.cgb_ctors_bound a.a.p hmik
  have hcsL : mg.cs.length = a.a.p.k + (ConLecheX86.Prove.F11.Blk.IIns.ctorsTake a.a.p mi).length + ci := by
    rw [hcs, List.length_append, List.length_append, hfsl, hgl]
  have hmlt : mi < a.a.p.members.length := hmik
  have hctorsOf : ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi = a.a.p.members[mi].ctors.length := by
    simp [ConLecheX86.Prove.F11.Blk.IIns.ctorsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmlt]
  have hslot2 : (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - ci) < 2 ^ 64 := by
    obtain ⟨hh0, hdrIn0, hShape0, -⟩ := hsh0
    obtain ⟨e0, -, -, -, -, -, -, hnct0, -, -⟩ := hShape0.2.2.2.2.2.2 mi hmlt
    have h1 : (BitVec.setWidth 32 (e0.getD 2 0#64 >>> 32)).toNat = a.a.p.members[mi].ctors.length := hnct0
    have h2 := (BitVec.setWidth 32 (e0.getD 2 0#64 >>> 32)).isLt
    lia
  simp only [MidMem, ConLecheX86.Prove.F11.Blk.IIns.slotsInd, pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp]
  by_cases hci : ci < ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi
  · have hcsl1 : mg.cs.length + 1 ≤ a.a.p.k + a.a.p.numCtors + a.a.p.recs.length := by lia
    have hlen9 : 9 + 8 * mg.cs.length ≤ mg.dws.length := by lia
    have hnz : BitVec.ofNat 64 (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - ci) ≠ 0#64 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot2] at this
      simp at this
      lia
    obtain ⟨hh0, hdrIn0, hShape0, rfl⟩ := hsh0
    obtain ⟨e0, hms0In, he0l, hn0, -, -, -, -, -, -⟩ := hShape0.2.2.2.2.2.2 mi hmlt
    obtain ⟨hh1, hdrIn1, hShape1, rfl⟩ := hsh1
    obtain ⟨e1, hms1In, he1l, -, -, -, -, -, -, hcs1⟩ := hShape1.2.2.2.2.2.2 mi hmlt
    have hag : e1.getD 2 0#64 = e.getD 2 0#64 := hagr e1 hms1In he1l
    obtain ⟨cw, hcwIn, hcwl, hcn, hct, hcf, hclps⟩ := hcs1 ci (by rw [← hctorsOf]; exact hci)
    have hcwIn' : InRO a.a.R (CsAddr hh1 e ci) cw := by
      have h' : lo32 e1 2 = lo32 e 2 := by simp only [lo32, hag]
      unfold CsAddr
      rw [← h']
      exact hcwIn
    have hcwRd : RdOK (CsAddr hh1 e ci) 24 := by
      have := ConLecheX86.Prove.F11.Blk.IIns.inRO_rdok hroa hcwIn'; rwa [hcwl] at this
    have hms0' : InRO a.a.R s.regs.rbp.toBitVec e0 := by rw [hrbp]; exact hms0In
    have hrdms : RdOK s.regs.rbp.toBitVec 40 := by
      have := ConLecheX86.Prove.F11.Blk.IIns.inRO_rdok hroa hms0'; rwa [he0l] at this
    have hdr0' : InRO a.a.R s.regs.rbx.toBitVec hh0 := by rw [hbx]; exact hdrIn0
    have hrdhdr : RdOK s.regs.rbx.toBitVec 72 := by
      have := ConLecheX86.Prove.F11.Blk.IIns.inRO_rdok hroa hdr0'; rwa [hShape0.1] at this
    have hwD : WrOK s.regs.r12.toBitVec 64 := by
      refine hra.2.2.2.within ?_
      have h1 := hroom.le2
      have h2 := (midRt (envTier W K I hI hN) dl mg).isLt
      have h3 : dl.toNat = a.rt.toNat := by rw [hdlrt]
      rw [hr12, ← hdlrt, bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      lia
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hw⟩ := ConLecheX86.Prove.F11.Blk.IIns.cgb_len8 (ConLecheX86.Prove.F11.Blk.IIns.cgb_dlDesc_len mg.dws mg.cs.length hlen9)
    rw [ConLecheX86.Prove.F11.Blk.IIns.cgb_dl_open dl mg.dws mg.cs.length hlen9, hw, ← hr12]
    rw [ConLecheX86.Prove.F11.Blk.IIns.cgb_ro_eq hcwIn', ConLecheX86.Prove.F11.Blk.IIns.cgb_ro_eq hms0', ConLecheX86.Prove.F11.Blk.IIns.cgb_ro_eq hdr0']
    have hws : [w0, w1, w2, w3, w4, w5, w6, w7].length = 8 := rfl
    have hhl0 : hh0.length = 9 := hShape0.1
    xnorm
    refine wpS_frame (A := ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - ci)) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ CsAddr hh1 e ci) ∗ (s.regs.r12.toBitVec ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7]) ∗
      (CsAddr hh1 e ci ↦₆₄ᵣ* cw) ∗ (s.regs.rbp.toBitVec ↦₆₄ᵣ* e0) ∗ (s.regs.rbx.toBitVec ↦₆₄ᵣ* hh0)) (by xent) (fun F0 hF0 => ?_)
    xrunH hk
    all_goals subst hF0
    all_goals first | (exfalso; rename_i hz; exact hnz (by simpa using hz)) | skip
    simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ]
    simp only [BitVec.ushiftRight_zero]
    obtain ⟨NW, hNW⟩ : ∃ NW : List (BitVec 64), NW = [5#64, putW (putW w1 0 .W32 (lo32 cw 0)) 4 .W32 (hi32 cw 0),
        cw.getD 2 0#64, BitVec.setWidth 64 (lo32 cw 1) <<< 32 ||| BitVec.setWidth 64 (hi32 hh0 1),
        BitVec.setWidth 64 (lo32 e0 0), 0#64, 0#64, 0#64] := ⟨_, rfl⟩
    rw [← hNW]
    have hn8 : NW.length = 8 := by rw [hNW]; rfl
    obtain ⟨CC, hCC⟩ : ∃ CC : CInfoH, CC = .ctorInfo ((a.a.p.members.getD mi default).ctors.getD ci default).1
        a.a.p.nP ((a.a.p.members.getD mi default).ctors.getD ci default).2
        (a.a.p.members.getD mi default).cvT.name := ⟨_, rfl⟩
    have hci' : ci < a.a.p.members[mi].ctors.length := by rw [← hctorsOf]; exact hci
    have hmg : a.a.p.members.getD mi default = a.a.p.members[mi] := ConLecheX86.Prove.F11.Blk.IIns.getD_eq _ _ hmlt _
    have hcg : (a.a.p.members.getD mi default).ctors.getD ci default = a.a.p.members[mi].ctors[ci]'hci' := by
      rw [hmg]; exact ConLecheX86.Prove.F11.Blk.IIns.getD_eq _ _ hci' _
    have hnp0 : (hi32 hh0 1).toNat = a.a.p.nP := hShape0.2.2.1
    have hGl : DescAtG a.a.b a.a.R [] NW (.ctorInfo ((a.a.p.members.getD mi default).ctors.getD ci default).1
        a.a.p.nP ((a.a.p.members.getD mi default).ctors.getD ci default).2
        (a.a.p.members.getD mi default).cvT.name) := by
      rw [hNW, hcg, hmg]; exact ConLecheX86.Prove.F11.Blk.IIns.cgb_desc_ctor hcn hct hcf hclps hnp0 hn0
    have hG : DescAtG a.a.b a.a.R [] NW CC := by rw [hCC]; exact hGl
    have hlvm := hslive.1 _ (List.getElem_mem hmlt)
    have hcvL : CVLiveN a.σ.store (a.a.p.members[mi].ctors[ci]'hci').1 := hlvm.2.2 _ (List.getElem_mem hci')
    have hLive : CInfoLive mg.σ.store CC := by
      rw [hCC, hcg, hmg]; exact ⟨ConLecheX86.Prove.F11.Blk.IIns.cgb_cvLiveN_ext hext hcvL, Leaf.LiveNm.ext hext hlvm.1.2.1⟩
    have hDA : DescAt a.a.b a.a.R [] NW CC := by
      rw [hNW, hCC, hcg, hmg]; exact ConLecheX86.Prove.F11.Blk.IIns.cgb_descAt_ctor hcn hct hcf hclps hnp0 hn0
    have hPush : PushOK mg.σ.store CC := ConLecheX86.Compose.Bridge.ovl_pushOK_of_desc hrep.1.wf hDA hLive
    have hnode : ∃ v, mg.σ.store.node? CC.cv.name = some (.n v) := by
      rw [hCC, hcg]; exact ConLecheX86.Prove.F11.Blk.IIns.cgb_live_N (ConLecheX86.Prove.F11.Blk.IIns.cgb_cvLiveN_ext hext hcvL).2.1
    have hsplitS := ConLecheX86.Prove.F11.Blk.IIns.cgb_split8 a.lo s.regs.rsp.toBitVec (by lia)
    have harea1 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := harea.below (n := 80) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    refine cgb_callX0 (envTier W K I hI hN) (X := fun y => Area0Facts y.x.env y.a.b) (F := ?F2) (by xtgt) hCM
      (⟨a.S, a.B, EnvV.pushAll mg.cs a.fe, mg.x, mg.σ, mg.φ, a.lo, a.lim, a.rb, midRt (envTier W K I hI hN) dl mg,
        a.rl, ⟨s.regs.r12.toBitVec, NW, CC, a.a.b, a.a.R, []⟩⟩ : IArgs (envTier W K I hI hN) CmA)
      ⟨hrep.2.2.1.rep.rws_len, hbtop⟩ ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc
      ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      simp only [IAt, cmSig, WRCells]
      rw [hsplitS]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs => exact ⟨rfl, rfl, hG, hLive⟩
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrtle hroom.le2
    case hxacc =>
      refine ⟨RdOK.of_wr ?_, hbacc, hroa, trivial⟩
      show WrOK s.regs.r12.toBitVec (8 * NW.length)
      rw [hn8]; exact hwD
    case harea => exact harea1
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      repeat (first
        | exact Runs.done (Or.inl (hEnd _ _ _ hg' (by rw [F7.callEntry_r14]; exact h14)
            (by rw [F7.callEntry_r15]; exact h15) hkept hm'))
        | replace hm' := ConLecheX86.Prove.F11.Blk.IIns.cgb_any_absorb hm')
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hxp
      obtain rfl := ConLecheX86.Prove.F11.Blk.IIns.cgb_pure_ok hM1
      simp only [IAt, cmSig, WRCells]
      refine ConLecheX86.Prove.F11.Blk.IIns.cgb_wpS_pure_r4 (fun hrt1e => ?_)
      subst hrt1e
      xrunH hk
      refine wpS_callIW (envTier W K I hI hN) (F := ?F3) (by xtgt) hOP
        (⟨a.S, a.B, EnvV.pushAll mg.cs a.fe, x1, mg.σ, φ1, a.lo, a.lim, a.rb, midRt (envTier W K I hI hN) dl mg,
          a.rl, ⟨s1.regs.rax.toBitVec, CC⟩⟩ : IArgs (envTier W K I hI hN) OvA)
        ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hwarg ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [IAt]
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs => exact ⟨rfl, hnode, hPush⟩
      case hrep => exact hrep1
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom1
      case hwarg => exact hxp
      case hacc => exact hka1
      case hracc => exact hra.mono hrtle hroom.le2
      case hxacc => trivial
      case harea => exact harea1
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        repeat (first
          | exact Runs.done (Or.inl (hEnd _ _ _ hg' (by rw [F7.callEntry_r14]; exact h14)
              (by rw [F7.callEntry_r15]; exact h15) hkept hm'))
          | replace hm' := ConLecheX86.Prove.F11.Blk.IIns.cgb_any_absorb hm')
      case hret =>
        intro s2 v2 σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
        have hσ2 : σ2 = (envTier W K I hI hN).I.bumpGen mg.σ := by
          have h' : (Except.ok ((), (envTier W K I hI hN).I.bumpGen mg.σ) : Except Stop (Unit × RState)) = .ok (v2, σ2) := hM2
          injection h' with h3
          exact (Prod.mk.inj h3).2.symm
        subst hσ2
        simp only [IAt]
        refine ConLecheX86.Prove.F11.Blk.IIns.cgb_wpS_pure_r4 (fun hrt2e => ?_)
        subst hrt2e
        have hdec : BitVec.ofNat 64 (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - ci) - 1#64 = BitVec.ofNat 64 (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - (ci + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          lia
        obtain ⟨M', hM'⟩ : ∃ M' : Mid (envTier W K I hI hN), M' = ⟨(envTier W K I hI hN).I.bumpGen mg.σ, x2, φ2, mg.cs ++ [CC], mg.tbs,
            mg.dws.take (1 + 8 * mg.cs.length) ++ NW ++ mg.dws.drop (9 + 8 * mg.cs.length), mg.rws, mg.wrs⟩ :=
          ⟨_, rfl⟩
        have hMσ : M'.σ = (envTier W K I hI hN).I.bumpGen mg.σ := by rw [hM']
        have hMx : M'.x = x2 := by rw [hM']
        have hMφ : M'.φ = φ2 := by rw [hM']
        have hMcs : M'.cs = mg.cs ++ [CC] := by rw [hM']
        have hMtbs : M'.tbs = mg.tbs := by rw [hM']
        have hMdws : M'.dws = mg.dws.take (1 + 8 * mg.cs.length) ++ NW ++ mg.dws.drop (9 + 8 * mg.cs.length) := by
          rw [hM']
        have hMrws : M'.rws = mg.rws := by rw [hM']
        have hMwrs : M'.wrs = mg.wrs := by rw [hM']
        have hMdl : M'.dws.length = mg.dws.length := by
          rw [hMdws]; exact ConLecheX86.Prove.F11.Blk.IIns.splice_length mg.dws NW mg.cs.length hn8 hlen9
        have hmid : midRt (envTier W K I hI hN) dl M' = midRt (envTier W K I hI hN) dl mg := by
          unfold midRt; rw [hMdl, hMrws]
        have hMW : midWR (envTier W K I hI hN) a dl M' = midWR (envTier W K I hI hN) a dl mg := by
          unfold midWR; rw [hMwrs]
        have hnew : DescAtE a.a.b a.a.R (midWR (envTier W K I hI hN) a dl mg) NW
            ((ConLecheX86.Prove.F11.Blk.IIns.dlTbs mg.tbs (mg.cs.length + 1))[mg.cs.length]'(by simp)) CC := by
          have hkm : a.a.p.k = a.a.p.members.length := rfl
          rw [ConLecheX86.Prove.F11.Blk.IIns.dlTbs_getElem_none mg.tbs (mg.cs.length + 1) mg.cs.length (by lia) (by lia), hCC]
          exact ⟨ConLecheX86.Prove.F11.Blk.IIns.descAtG_wr_mono (fun _ h => by cases h) hGl, trivial⟩
        have hpk2 := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk
          (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        have hok' : MidOK (envTier W K I hI hN) a CR0 dl M' := by
          refine ⟨by rw [hMdl]; exact hd0, by rw [hMdws, ConLecheX86.Prove.F11.Blk.IIns.cgb_splice_getD0 _ _ _ hn8 hlen9]; exact hd1,
            by rw [hMtbs]; exact htl, by rw [hMtbs]; exact hts, by rw [hMtbs]; exact hTQ,
            by rw [hMcs, List.length_append, List.length_singleton]; lia,
            by rw [hMcs, hMx, hMσ, ConLecheX86.Prove.F11.Blk.IIns.pushAll_snoc]; exact hrep2,
            by rw [hMx]; exact ConLecheX86.F2.Prove.F11.IGeom.trans _ (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo hgeo1) hgeo2,
            by rw [hMx]; exact hka2, by rw [hMσ, (envTier W K I hI hN).bumpGen_eq]; exact hext,
            by rw [hMφ]; exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ),
            by rw [hMσ, hMx]; exact hpk2, hdlrt,
            by rw [hmid, hMdl, hMrws]; exact hmrt, by rw [hmid]; exact hrtle, by rw [hmid]; exact hroom2,
            ?_, by rw [hMdl, hMwrs, hMrws]; exact hwr, ?_, ?_⟩
          · rw [hMcs, hMx]
            refine cgb_recs_of_rep (fe := a.fe) (σ := (envTier W K I hI hN).I.bumpGen mg.σ) ?_
            rw [ConLecheX86.Prove.F11.Blk.IIns.pushAll_snoc]; exact hrep2
          · rw [hMcs, hMtbs, hMdws, hMW]
            exact ConLecheX86.Prove.F11.Blk.IIns.desc_step (W := midWR (envTier W K I hI hN) a dl mg) (fun _ h => h) hn8 hlen9 hdesc hnew
          ·
            exact MidFire.step (c := CC) (nw := NW) (fv := .plain) hfire hMcs hMdws hn8 hlen9
              (by rw [hMW]; exact fun _ h => h)
              (by rw [hMσ, (envTier W K I hI hN).bumpGen_eq]; exact ConLecheX86.Model.Store.Ext.refl _)
              (by rw [hCC]; trivial) trivial
        xrunH hk
        xcut (.ctor dl isRec mi (ci + 1) M')
        · refine ⟨⟨htsp, hbx, h14, h15, hS, hB, (by first | rfl | exact hdf), hkept, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
            hok', hbnd, hr13, hmik, (by lia), ?_, ⟨hh0, ⟨hh0, hdrIn0, hShape0, rfl⟩, hrbp, hSNC, hSNR⟩,
            ⟨fs, σ0, σf, hir, hft, ?_, ?_⟩⟩
          · rw [hMcs, List.length_append, List.length_singleton]
            first
              | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              | (rw [hr12, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ConLecheX86.Prove.F11.Blk.IIns.wr_ofs_add]
                 congr 2)
          · rw [hMcs, hcs, ConLecheX86.Prove.F11.Blk.IIns.groupTake_succ a.a.p hci, ← hCC, List.append_assoc]
          ·
            rw [hMσ, hMcs, List.length_append, List.length_singleton, hσf] <;> rfl
        · refine SepProp.Satisfies.mono (X86WP.Heap.Entails.sepExists_right c2
            (X86WP.Heap.Entails.sepExists_right hh1
              (X86WP.Heap.Entails.sepExists_right e (SepProp.entails_refl _)))) ?_
          rw [pure_sepConj_of_true ⟨⟨hh1, hdrIn1, hShape1, rfl⟩, hmsIn, helen⟩]
          simp only [MidMem, ConLecheX86.Prove.F11.Blk.IIns.slotsInd, pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp]
          rw [hMx, hMφ, hmid, hMdl, hMdws, hMrws, ← hdec, ← ConLecheX86.Prove.F11.Blk.IIns.cgb_csAddr_succ hh1 e ci,
            ConLecheX86.Prove.F11.Blk.IIns.cgb_dl_split3 dl _ NW _ mg.cs.length (ConLecheX86.Prove.F11.Blk.IIns.cgb_take_len _ _ hlen9) hn8, ← hr12,
            ConLecheX86.Prove.F11.Blk.IIns.cgb_ro_eq hcwIn', ConLecheX86.Prove.F11.Blk.IIns.cgb_ro_eq hms0', ConLecheX86.Prove.F11.Blk.IIns.cgb_ro_eq hdr0']
          rw [hsplitS] at hm
          xnormt
          xsep hm
        · have := meas_ctor_ctor (envTier W K I hI hN) hbnd hci
          lia
  · have hceq : ci = ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi := by lia
    subst hceq
    rw [show BitVec.ofNat 64 (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi) = 0#64 by rw [Nat.sub_self]]
    have hr13p : 1 ≤ s.regs.r13.toBitVec.toNat := by lia
    xrunH hk
    xcut (.mem dl isRec (mi + 1) mg)
    · refine ⟨⟨htsp, hbx, h14, h15, hS, hB, (by first | rfl | exact hdf), hkept, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
        hok, hbnd, ?_, hmik, hr12, ⟨hdr0, hsh0, ?_, hSNC, hSNR⟩, ⟨fs, σ0, σf, hir, hft, ?_, hσf⟩⟩
      · first | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | (rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia)
      · rw [hrbp]; exact ConLecheX86.Prove.F11.Blk.IIns.cgb_msAddr_succ hdr0 mi
      · rw [hcs, ConLecheX86.Prove.F11.Blk.IIns.ctorsTake_succ a.a.p hmik, List.append_assoc]
    · refine SepProp.Satisfies.mono (X86WP.Heap.Entails.sepExists_right 0#64
        (X86WP.Heap.Entails.sepExists_right (CsAddr hdr1 e (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi))
          (X86WP.Heap.Entails.sepExists_right c2 (SepProp.entails_refl _)))) ?_
      simp only [MidMem, ConLecheX86.Prove.F11.Blk.IIns.slotsInd, pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp]
      xnormt
      xsep hm
    · have := meas_ctor_mem (envTier W K I hI hN) hbnd (mi := mi)
      lia

end ConLecheX86.F2.Prove.F11.Blk.IIns
