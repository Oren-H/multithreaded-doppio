import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F5.HasLooseBVar
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5

/-- `has_loose_bvar_in(rdi d, rsi w, rdx e)`. -/
structure HLB where
  d : Nat
  w : Nat
  e : Handle

def HLB.regs (σ : RState) (x : HLB) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.d ∧ t.regs.rsi.toBitVec.toNat = x.w ∧ t.regs.rdx.toBitVec.toNat = x.e ∧
    (σ.store.decodeE x.e).isSome

theorem sat_sepExists {α : Sort _} {P : α → SepProp} {m : Mem 64} (h : m ⊨ ∃∗ x, P x) :
    ∃ x, m ⊨ P x := by
  obtain ⟨hp, ⟨x, hx⟩, hk⟩ := h
  exact ⟨x, hp, hx, hk⟩

/-- A pure factor in front of an assertion is a fact about the heap's ghost, not about the memory. -/
theorem sat_pure {φ : Prop} {P : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  rw [pure_sepConj] at h
  obtain ⟨hp, ⟨hφ, hP⟩, hk⟩ := h
  exact ⟨hφ, hp, hP, hk⟩

variable [XHost]

structure LbvView (V : ConLecheX86.F2.Prove.F7.KView) where
  /-- LBV's image: the base word at `S + 1488` and the table's words -/
  lbvI : V.Kept → Read.LbvImg
  /-- the kept tables' cells without LBV's two -/
  krest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  /-- the table's two cells are carved out of the kept cells -/
  cells : ∀ S B k, V.keptCells S B k = ((lbvI k).cells S ∗ krest S B k)
  /-- `lbvReadC`'s three argument facts, from the view's `keptOK` -/
  ok : ∀ {fe img k σ}, V.keptOK fe img k σ →
    (lbvI k).ws.length = Read.lbvWords ∧ (lbvI k).base.toNat + 8 * Read.lbvWords ≤ 2 ^ 64 ∧
      (lbvI k).OK σ.store
  /-- the table's access facts, from the view's `keptAcc` -/
  acc : ∀ {S B k}, V.keptAcc S B k → (lbvI k).acc S
  /-- **the write-back law** (`lbvReadC`'s post): new words at the same base and length, sound at the same
  store, are `keptOK` again at that state with the same geometry and the frame unchanged -/
  back : ∀ {fe img k σ} (ws : List (BitVec 64)), V.keptOK fe img k σ →
    ws.length = Read.lbvWords → Read.LbvImg.OK ⟨(lbvI k).base, ws⟩ σ.store →
    ∃ k', V.keptOK fe img k' σ ∧ V.keptGeom k k' ∧ lbvI k' = ⟨(lbvI k).base, ws⟩ ∧
      ∀ S B, krest S B k' = krest S B k

/-- **`has_loose_bvar_in` in the knot form**. -/
def hlbInKV (V : ConLecheX86.F2.Prove.F7.KView) (nd : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs V HLB) :=
  ConLecheX86.F2.Prove.F7.rmC V { regs := HLB.regs, res := resB, need := nd } (fun x _ _ => hasLooseBVarInH x.d x.w x.e) fuelTop

/-- The knot's cells without the reader's three and without LBV's table. -/
def restK (V : ConLecheX86.F2.Prove.F7.KView) (L : LbvView V) (a : ConLecheX86.F2.Prove.F7.KArgs V HLB) : SepProp :=
  (((a.S + 72#64) ↦₆₄ BitVec.ofNat 64 a.x.img.top) ∗ ((a.S + 80#64) ↦₆₄ BitVec.ofNat 64 a.x.img.limit) ∗ ((a.S + 88#64) ↦₆₄ BitVec.ofNat 64 (a.x.img.limit - 3)) ∗
    HotCellsApp2 a.S a.x.img.tapp ∗
    HotCellsLam2 a.S a.x.img.tlam ∗
    HotCellsPi2 a.S a.x.img.tpi) ∗
  (V.T.cells a.S a.x.tv ∗ V.envCells a.S a.B a.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (a.S + 8192#64) a.x.hs ∗
    L.krest a.S a.B a.x.kept) ∗
  (FuelCell a.S a.φ ∗ TowerCell a.S a.e)

/-- The reader's ghost at a knot call. -/
def rdOf (V : ConLecheX86.F2.Prove.F7.KView) (a : ConLecheX86.F2.Prove.F7.KArgs V HLB) : ConLecheX86.F2.Prove.F5.Read.RdArgs := ⟨a.σ.store, a.x.img, a.lim, a.lo⟩

/-- The reader's ghost at a knot call, lent LBV's table. -/
def lbvOf (V : ConLecheX86.F2.Prove.F7.KView) (L : LbvView V) (a : ConLecheX86.F2.Prove.F7.KArgs V HLB) : ConLecheX86.F2.Prove.F5.Read.LbvArgs :=
  ⟨rdOf V a, L.lbvI a.x.kept⟩

/-- The knot's memory is the reader's plus the rest (at an entry with `r14 = S`, `r15 = B`). -/
theorem pre_split (V : ConLecheX86.F2.Prove.F7.KView) (L : LbvView V) (nd : Nat) (a : ConLecheX86.F2.Prove.F7.KArgs V HLB) (t : MachineData) (R : SepProp)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B) :
    ((hlbInKV V nd).pre a t ∗ R) = (ConLecheX86.F2.Prove.F5.Read.LbvCells (lbvOf V L a) t ∗ (restK V L a ∗ R)) := by
  simp only [hlbInKV, ConLecheX86.F2.Prove.F7.rmC, ConLecheX86.F2.Prove.F5.Read.LbvCells, ConLecheX86.F2.Prove.F5.Read.RdCells, rdOf, lbvOf, restK, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords,
    LimitCell, L.cells, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

/-- **The reader's cells back, with the memo's new words, are the knot's cells at the written-back image.**
The miss writes the table, so the words that come back are `ws'` at the same base; `back` turns them into a
kept image `k'`, and this is the heap equation that re-assembles the knot's own cells from them. -/
theorem post_split (V : ConLecheX86.F2.Prove.F7.KView) (L : LbvView V) (nd : Nat) (a : ConLecheX86.F2.Prove.F7.KArgs V HLB) (t : MachineData)
    (k' : V.Kept) (ws' : List (BitVec 64))
    (hlbv : L.lbvI k' = ⟨(L.lbvI a.x.kept).base, ws'⟩)
    (hkr : ∀ S B, L.krest S B k' = L.krest S B a.x.kept)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B) :
    ((ConLecheX86.F2.Prove.F5.Read.RdCells (rdOf V a) t ∗ Read.LbvImg.cells ⟨(L.lbvI a.x.kept).base, ws'⟩ a.S) ∗
        restK V L a)
      = (hlbInKV V nd).pre { a with x := { a.x with kept := k' } } t := by
  simp only [hlbInKV, ConLecheX86.F2.Prove.F7.rmC, ConLecheX86.F2.Prove.F5.Read.RdCells, rdOf, restK, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell,
    L.cells, hlbv, hkr, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

/-- The knot's cells at the written-back image stand for its post, given the post's facts. -/
theorem pre_post (V : ConLecheX86.F2.Prove.F7.KView) (nd : Nat) (a : ConLecheX86.F2.Prove.F7.KArgs V HLB) (t s : MachineData) (b : Bool)
    (k' : V.Kept)
    (hrun : hasLooseBVarInH a.a.d a.a.w a.a.e a.σ = .ok (b, a.σ)) (hres : s.regs.rax.toBitVec.toNat = b.toNat)
    (hrep : ConLecheX86.F2.Prove.F7.KRep V a.fe a.x a.σ) (hk' : V.keptOK a.fe a.x.img k' a.σ)
    (hgk : V.keptGeom a.x.kept k') :
    (hlbInKV V nd).pre { a with x := { a.x with kept := k' } } t ⊢ (hlbInKV V nd).post a t s := by
  intro h hp
  have hgeom : ConLecheX86.F2.Prove.F7.KGeom V a.x { a.x with kept := k' } :=
    ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, hgk⟩
  have hrep' : ConLecheX86.F2.Prove.F7.KRep V a.fe { a.x with kept := k' } a.σ :=
    ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hk'⟩
  exact ⟨b, a.σ, { a.x with kept := k' }, a.φ,
    (pure_intro (P := (hlbInKV V nd).pre { a with x := { a.x with kept := k' } } t)
      ⟨hrun, hres, hrep', hgeom, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩) h hp⟩

theorem hlbInKV_of_readC {V : ConLecheX86.F2.Prove.F7.KView} {nd : Nat} (L : LbvView V)
    (hc : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    (hlbInKV V nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, ⟨hd, hw, he, hdec⟩, hrep, _, _, hslack, _⟩ := hargs
  obtain ⟨hka, _, harea⟩ := hacc
  have hkok : V.keptOK a.fe a.x.img a.x.kept a.σ := hrep.2.2.2.2
  obtain ⟨hlen, hwrap, hliok⟩ := L.ok hkok
  have hsplit := pre_split V L nd a t.noMem R h14 h15
  rw [hsplit] at hcall
  have hargs' : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.args (lbvOf V L a) t.noMem := by
    refine ⟨hrep.1, ?_, hlen, hwrap, hliok, ?_⟩
    · simp only [cStackSlack] at hslack; simp only [lbvOf, rdOf]; omega
    · show (a.σ.store.decodeE t.regs.rdx.toBitVec.toNat).isSome
      rw [show t.regs.rdx.toBitVec.toNat = a.a.e from he]; exact hdec
  have hacc' : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.acc (lbvOf V L a) t.noMem := by
    refine ⟨?_, ?_, harea, ?_⟩
    · show RdOK t.regs.r15.toBitVec (4 * a.x.img.us.length)
      rw [show t.regs.r15.toBitVec = a.B from h15]; exact hka.1.2.1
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


end ConLecheX86.F2.Prove.F5.HasLooseBVar
