import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.M3a.LiftLink
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F5.HasLooseBVarF11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5

open ConLecheX86.Prove.F11 (HlbArgs)
open ConLecheX86.F2.Prove.F11 (TierI hasLooseBVarInK hlbInK)
open ConLecheX86.F2.Prove.F5.HasLooseBVar (LbvView sat_sepExists sat_pure)

variable [XHost]

/-- The knot's cells without the reader's three and without LBV's table. -/
def restK (V : ConLecheX86.F2.Prove.F7.KView) (L : LbvView V) (a : ConLecheX86.F2.Prove.F7.KArgs V HlbArgs) : SepProp :=
  (((a.S + 72#64) ↦₆₄ BitVec.ofNat 64 a.x.img.top) ∗ ((a.S + 80#64) ↦₆₄ BitVec.ofNat 64 a.x.img.limit) ∗ ((a.S + 88#64) ↦₆₄ BitVec.ofNat 64 (a.x.img.limit - 3)) ∗
    HotCellsApp2 a.S a.x.img.tapp ∗
    HotCellsLam2 a.S a.x.img.tlam ∗
    HotCellsPi2 a.S a.x.img.tpi) ∗
  (V.T.cells a.S a.x.tv ∗ V.envCells a.S a.B a.x.env ∗ (ConLecheX86.Prove.Store.pointsToWords32 (a.S + 8192#64) a.x.hs) ∗
    L.krest a.S a.B a.x.kept) ∗
  (FuelCell a.S a.φ ∗ TowerCell a.S a.e)

/-- The reader's ghost at a knot call. -/
def rdOf (V : ConLecheX86.F2.Prove.F7.KView) (a : ConLecheX86.F2.Prove.F7.KArgs V HlbArgs) : Read.RdArgs := ⟨a.σ.store, a.x.img, a.lim, a.lo⟩

/-- The reader's ghost at a knot call, lent LBV's table. -/
def lbvOf (V : ConLecheX86.F2.Prove.F7.KView) (L : LbvView V) (a : ConLecheX86.F2.Prove.F7.KArgs V HlbArgs) : Read.LbvArgs :=
  ⟨rdOf V a, L.lbvI a.x.kept⟩

/-- The knot form over `HlbArgs` at a view (`hasLooseBVarInK T nd` and `hlbInK T nd` are it at `T.V`). -/
def hlbK (V : ConLecheX86.F2.Prove.F7.KView) (nd : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs V HlbArgs) :=
  ConLecheX86.F2.Prove.F7.rmC V { regs := HlbArgs.regs, res := resB, need := nd } (fun x _ _ => hasLooseBVarInH x.d x.w x.e) fuelTop

theorem pre_split (V : ConLecheX86.F2.Prove.F7.KView) (L : LbvView V) (nd : Nat) (a : ConLecheX86.F2.Prove.F7.KArgs V HlbArgs) (t : MachineData) (R : SepProp)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B) :
    ((hlbK V nd).pre a t ∗ R) = (Read.LbvCells (lbvOf V L a) t ∗ (restK V L a ∗ R)) := by
  simp only [hlbK, ConLecheX86.F2.Prove.F7.rmC, Read.LbvCells, Read.RdCells, rdOf, lbvOf, restK, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords,
    LimitCell, L.cells, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

/-- **The reader's cells back, with the memo's new words, are the knot's cells at the written-back image**. -/
theorem post_split (V : ConLecheX86.F2.Prove.F7.KView) (L : LbvView V) (nd : Nat) (a : ConLecheX86.F2.Prove.F7.KArgs V HlbArgs) (t : MachineData)
    (k' : V.Kept) (ws' : List (BitVec 64))
    (hlbv : L.lbvI k' = ⟨(L.lbvI a.x.kept).base, ws'⟩)
    (hkr : ∀ S B, L.krest S B k' = L.krest S B a.x.kept)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B) :
    ((Read.RdCells (rdOf V a) t ∗ Read.LbvImg.cells ⟨(L.lbvI a.x.kept).base, ws'⟩ a.S) ∗
        restK V L a)
      = (hlbK V nd).pre { a with x := { a.x with kept := k' } } t := by
  simp only [hlbK, ConLecheX86.F2.Prove.F7.rmC, Read.RdCells, rdOf, restK, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell,
    L.cells, hlbv, hkr, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

/-- The knot's cells at the written-back image stand for its post, given the post's facts. -/
theorem pre_post (V : ConLecheX86.F2.Prove.F7.KView) (nd : Nat) (a : ConLecheX86.F2.Prove.F7.KArgs V HlbArgs) (t s : MachineData) (b : Bool)
    (k' : V.Kept)
    (hrun : hasLooseBVarInH a.a.d a.a.w a.a.e a.σ = .ok (b, a.σ)) (hres : s.regs.rax.toBitVec.toNat = b.toNat)
    (hrep : ConLecheX86.F2.Prove.F7.KRep V a.fe a.x a.σ) (hk' : V.keptOK a.fe a.x.img k' a.σ)
    (hgk : V.keptGeom a.x.kept k') :
    (hlbK V nd).pre { a with x := { a.x with kept := k' } } t ⊢ (hlbK V nd).post a t s := by
  intro h hp
  have hgeom : ConLecheX86.F2.Prove.F7.KGeom V a.x { a.x with kept := k' } :=
    ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, hgk⟩
  have hrep' : ConLecheX86.F2.Prove.F7.KRep V a.fe { a.x with kept := k' } a.σ :=
    ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hk'⟩
  exact ⟨b, a.σ, { a.x with kept := k' }, a.φ,
    (pure_intro (P := (hlbK V nd).pre { a with x := { a.x with kept := k' } } t)
      ⟨hrun, hres, hrep', hgeom, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩) h hp⟩

theorem hlbK_of_readC {V : ConLecheX86.F2.Prove.F7.KView} {nd : Nat} (L : LbvView V)
    (hc : Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    (hlbK V nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, ⟨hd, hw, he, hlive⟩, hrep, _, _, hslack, _⟩ := hargs
  obtain ⟨hka, _, harea⟩ := hacc
  have hkok : V.keptOK a.fe a.x.img a.x.kept a.σ := hrep.2.2.2.2
  obtain ⟨hlen, hwrap, hliok⟩ := L.ok hkok
  have hsplit := pre_split V L nd a t.noMem R h14 h15
  rw [hsplit] at hcall
  have hargs' : Read.hasLooseBVarInC.args (lbvOf V L a) t.noMem := by
    refine ⟨hrep.1, ?_, hlen, hwrap, hliok, ?_⟩
    · simp only [cStackSlack] at hslack; simp only [lbvOf, rdOf]; omega
    · show (a.σ.store.decodeE t.regs.rdx.toBitVec.toNat).isSome
      rw [show t.regs.rdx.toBitVec.toNat = a.a.e from he]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (a.σ.store.viewE? a.a.e).isSome = true from hlive)
      exact ConLecheX86.Link.decodeE_isSome_of_view hrep.1.wf hv
  have hacc' : Read.hasLooseBVarInC.acc (lbvOf V L a) t.noMem := by
    refine ⟨?_, ?_, harea, ?_⟩
    · show RdOK t.regs.r15.toBitVec (4 * a.x.img.us.length)
      rw [show t.regs.r15.toBitVec = a.B from h15]; exact RdOK.of_wr hka.1.2.1
    · show RdOK (t.regs.r14.toBitVec + 56#64) 8
      rw [show t.regs.r14.toBitVec = a.S from h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by omega))
    · show (L.lbvI a.x.kept).acc t.regs.r14.toBitVec
      rw [h14]; exact L.acc hka.2.2.2.2
  refine eventually_weaken _ _ _ _ ?_ (hc (lbvOf V L a) (restK V L a ∗ R) ra t hcall hargs' hacc' hstk)
  intro st hout
  rcases hout with ⟨hpc, hret, hkept, hres⟩ | ⟨hend, hmem⟩
  · left
    obtain ⟨b, hb, hrax⟩ := hres
    have hrun : hasLooseBVarInH a.a.d a.a.w a.a.e a.σ = .ok (b, a.σ) := by
      refine ConLecheX86.F2.Prove.F5.HLB.hasLooseBVarInH_run ?_
      rw [← hd, ← hw, ← he]; exact hb
    obtain ⟨h1, h2, h3, hm⟩ := hret
    refine ⟨hpc, ⟨h1, h2, h3, ?_⟩, hkept, trivial⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m hm' => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m2 hm2 => ?_) hm') hm
    simp only [ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC, ConLecheX86.F2.Prove.F5.Read.lbvReadC, lbvOf, sepExists_sepConj] at hm2
    obtain ⟨ws', hm3⟩ := sat_sepExists hm2
    rw [sepConj_assoc] at hm3
    obtain ⟨⟨hws', hwok⟩, hm4⟩ := sat_pure hm3
    obtain ⟨k', hk', hgk, hlbv, hkr⟩ := L.back ws' hkok hws' hwok
    have h14' : t.regs.r14.toBitVec = a.S := h14
    rw [← sepConj_assoc, h14',
      post_split V L nd a t.noMem k' ws' hlbv hkr h14 h15] at hm4
    exact SepProp.Satisfies.mono
      (sepConj_mono_left (pre_post V nd a t.noMem st.data.noMem b k' hrun hrax hrep hk' hgk)) hm4
  · right
    refine ⟨hend, ?_⟩
    refine SepProp.Satisfies.mono ?_ hmem
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

/-- **B76**: every premise `(hasLooseBVarInK T _).Meets 0 "has_loose_bvar_in"`. -/
theorem hasLooseBVarInK_of_readC (T : TierI) {nd : Nat} (L : LbvView T.V)
    (hc : Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    (hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") :=
  hlbK_of_readC (V := T.V) L hc

/-- **B76**: every premise `(hlbInK T _).Meets 0 "has_loose_bvar_in"`. -/
theorem hlbInK_of_readC (T : TierI) {nd : Nat} (L : LbvView T.V)
    (hc : Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    (hlbInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") :=
  hlbK_of_readC (V := T.V) L hc


end ConLecheX86.F2.Prove.F5.HasLooseBVarF11
