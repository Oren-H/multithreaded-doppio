import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KnotWords LimitCell FuelCell TowerCell LiveE)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5.Read
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)

namespace ConLecheX86.F2.Prove.F11.StreamClosedK
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## The consequence rule with the inner contract's `res` in the post step -/

open Std Std.ExtHashMap in
/-- **`Contract.Meets.refine` with `res` in the post step**: as `refine`, but the memory step of the return may use
the inner contract's `res` at that return. -/
theorem meets_refine_res [XHost] {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-! ## The frame: the knot's cells besides the reader's -/

/-- The store's cells besides the arena words (`StoreCells` without its first part). -/
def storeRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

/-- The knot image's cells besides the store's (`KCells` without its first part). -/
def kRest (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

def kRestLbv [XHost] {L2 : Lim2} (V : KView) (K : KeptKRel L2 V) (L : KeptLbv L2 V K) (S B : BitVec 64) (x : KImg V) :
    SepProp :=
  V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    (ConLecheX86.Prove.Kept.XCells S (K.xi x.kept) ∗ ConLecheX86.Prove.Kept.PairCells S (K.pi x.kept) ∗
      ConLecheX86.Prove.Kept.LGCells S (K.li x.kept) ∗ ConLecheX86.Prove.Store.T1MCells S (K.t1m x.kept) ∗
      ConLecheX86.Prove.Store.T2MCells S (K.t2m x.kept) ∗ L.krest S B x.kept)

def frameK [XHost] {L2 : Lim2} (V : KView) (K : KeptKRel L2 V) (L : KeptLbv L2 V K) (S B : BitVec 64) (x : KImg V) (φ : Nat)
    (e : Bool) : SepProp :=
  (storeRest S x.img ∗ kRestLbv V K L S B x) ∗ (FuelCell S φ ∗ TowerCell S e)

/-- The knot's pre is the reader's cells and LBV's table beside the frame (the table comes out of the kept tables
by `K.cells` and `L.cells`, each an equation of the view's own cells, so no word is owned twice). -/
theorem pre_split [XHost] {L2 : Lim2} {V : KView} {K : KeptKRel L2 V} (L : KeptLbv L2 V K) {S B r14 r15 : BitVec 64}
    (h14 : r14 = S) (h15 : r15 = B) (x : KImg V) (lim : BitVec 64) (φ : Nat) (e : Bool) (M : SepProp) :
    KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗ M ⊢
      (((X86WP.Heap.pointsToWords32 r15 x.img.us) ∗ ((r14 + 56#64) ↦₆₄ lim) ∗ M) ∗ (L.lbvI x.kept).cells r14) ∗
        frameK V K L S B x φ e := by
  subst h14 h15
  simp only [KCells, StoreCells2, KnotWords, LimitCell, frameK, kRestLbv, storeRest,
    K.cells, L.cells, emp_sepConj, sepConj_assoc]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]
  all_goals exact entails_refl _

/-- The reader's cells and the table it hands back, beside the frame, are the knot's cells at the image whose kept
tables hold the new table (`L.back`'s `k'`): the X-map, the PAIR, T15 and the frame `krest` are the same there, and
LBV's image is the same base with the new words. -/
theorem post_join [XHost] {L2 : Lim2} {V : KView} {K : KeptKRel L2 V} (L : KeptLbv L2 V K) {S B r14 r15 : BitVec 64}
    (h14 : r14 = S) (h15 : r15 = B) (x x' : KImg V) (ws' : List (BitVec 64))
    (himg : x'.img = x.img) (htv : x'.tv = x.tv) (henv : x'.env = x.env) (hhs : x'.hs = x.hs)
    (hlbv : L.lbvI x'.kept = ⟨(L.lbvI x.kept).base, ws'⟩)
    (hxi : K.xi x'.kept = K.xi x.kept) (hpi : K.pi x'.kept = K.pi x.kept)
    (hli : K.li x'.kept = K.li x.kept) (ht1 : K.t1m x'.kept = K.t1m x.kept) (ht2 : K.t2m x'.kept = K.t2m x.kept)
    (hkrest : ∀ S B, L.krest S B x'.kept = L.krest S B x.kept)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (M : SepProp) :
    (((X86WP.Heap.pointsToWords32 r15 x.img.us) ∗ ((r14 + 56#64) ↦₆₄ lim) ∗ M) ∗
        LbvImg.cells ⟨(L.lbvI x.kept).base, ws'⟩ r14) ∗ frameK V K L S B x φ e ⊢
      KCells V S B x' ∗ KnotWords S lim φ e ∗ emp ∗ M := by
  subst h14 h15
  simp only [KCells, StoreCells2, KnotWords, LimitCell, frameK, kRestLbv, storeRest,
    himg, htv, henv, hhs, K.cells, L.cells, hlbv, hxi, hpi, hli, ht1, ht2, hkrest,
    emp_sepConj, sepConj_assoc]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]
  all_goals exact entails_refl _

/-! ## The bridge -/

theorem kgeom_refl (V : KView) (x : KImg V) : KGeom V x x :=
  ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩

/-- The image with new kept tables keeps the knot's geometry, when the view's own `keptGeom` holds of the two (what
`KeptLbv.back` gives for a write-back of LBV's words). -/
theorem kgeom_kept (V : KView) (x : KImg V) (k' : V.Kept) (h : V.keptGeom x.kept k') :
    KGeom V x ⟨x.img, x.tv, x.env, k', x.hs⟩ :=
  ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, h⟩

theorem isSome_dec {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨E, hE⟩ := StreamClosed.dec_of_view hwf hl
  rw [hE]; rfl

variable [XHost]

/-- **`ib_stream_closed` in the knot form**: wherever the code at `ib_stream_closed` meets the reader-form contract
`closedC`, it meets `closedK T nd` for every tier view `T` and every stack need `nd ≥ 32`:
`rax` is the Boolean M4b's `streamClosed s g` returns at the tier's context on the knot's state, the state, the image
and the fuel word as at the call; or a give-up. -/
theorem closedK_of {T : TierI} {L2 : Lim2} {K : KeptKRel L2 T.V} (L : KeptLbv L2 T.V K) {nd : Nat} (hnd : 32 ≤ nd)
    (h : StreamClosed.closedC.Meets 0 (Kraken.Labels.label! "ib_stream_closed")) :
    (closedK T nd).Meets 0 (Kraken.Labels.label! "ib_stream_closed") := by
  refine meets_refine_res h ?_
  intro y t m R hargs hacc _
  obtain ⟨h14, h15, ⟨hrdi, hrsi, hla, hlb⟩, hrep, -, -, hslack, hneed⟩ := hargs
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hslack' : y.lo.toNat + 1048576 ≤ y.lim.toNat := hslack
  obtain ⟨hka, -, harea⟩ := hacc
  have hkept : T.V.keptOK y.fe y.x.img y.x.kept y.σ := hrep.2.2.2.2
  obtain ⟨hlen0, hfit0, hok0⟩ := L.ok hkept
  refine ⟨⟨⟨y.σ.store, y.x.img, y.lim, y.lo⟩, L.lbvI y.x.kept⟩,
    frameK T.V K L y.S y.B y.x y.φ y.e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact pre_split L h14 h15 y.x y.lim y.φ y.e _
  ·
    refine ⟨hrep.1, ?_, ?_, ?_, ?_, hlen0, hfit0, hok0⟩
    · show y.lo.toNat + 64 ≤ y.lim.toNat
      omega
    · show y.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show (y.σ.store.decodeE t.noMem.regs.rdi.toBitVec.toNat).isSome
      rw [hrdi]; exact isSome_dec hrep.1.wf hla
    · show (y.σ.store.decodeE t.noMem.regs.rsi.toBitVec.toNat).isSome
      rw [hrsi]; exact isSome_dec hrep.1.wf hlb
  ·
    refine ⟨?_, ?_, harea, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact RdOK.of_wr hka.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (WrOK.sub hka.1.1 56 8 (by decide))
    · show (L.lbvI y.x.kept).acc t.noMem.regs.r14.toBitVec
      rw [h14]; exact L.acc hka.2.2.2.2
  ·
    intro s hr
    obtain ⟨b, hb, hax⟩ := hr
    have hrun := @hb RState T.I y.σ (T.store_eq y.σ)
    rw [hrdi, hrsi] at hrun
    simp only [StreamClosed.closedC]
    rw [sepExists_sepConj]
    refine sepExists_elim ?_
    intro ws'
    rw [sepConj_assoc]
    refine pure_elim ?_
    rintro ⟨hlen, hok⟩
    obtain ⟨k', hkept', hgeom, hxi, hpi, hli, ht1, ht2, hlbv, hkrest⟩ := L.back ws' hkept hlen hok
    refine entails_trans (post_join L h14 h15 y.x ⟨y.x.img, y.x.tv, y.x.env, k', y.x.hs⟩ ws'
      rfl rfl rfl rfl hlbv hxi hpi hli ht1 ht2 hkrest y.lim y.φ y.e _) ?_
    exact Entails.sepExists_right b (Entails.sepExists_right y.σ
      (Entails.sepExists_right ⟨y.x.img, y.x.tv, y.x.env, k', y.x.hs⟩
        (Entails.sepExists_right y.φ (SepProp.pure_intro
          ⟨hrun, hax, ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hkept'⟩,
            kgeom_kept T.V y.x k' hgeom, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩))))
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he

theorem ib_stream_closed_meetsK {T : TierI} {L2 : Lim2} {K : KeptKRel L2 T.V} (L : KeptLbv L2 T.V K) {nd : Nat} (hnd : 32 ≤ nd)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_closed k)
    (hhlb : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    (closedK T nd).Meets 0 (Kraken.Labels.label! "ib_stream_closed") :=
  closedK_of L hnd (StreamClosed.ib_stream_closed_meets hk hhlb)

end ConLecheX86.F2.Prove.F11.StreamClosedK
