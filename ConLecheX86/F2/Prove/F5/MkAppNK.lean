import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Compose.Bridge.Room
import X86WP.Heap.LendContract
import ConLecheX86.M3a.RedLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.WhnfCore (MA)
open ConLecheX86.F2.Prove.F7.WhnfCore (mkAppNK)
open ConLecheX86.Compose.Bridge (withArea meets_area)

namespace ConLecheX86.F2.Prove.F5.MkAppNK
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.MkAppNK

open ConLecheX86.F2.Prove.F5.MkAppN (Args mkAppNC cellAt)

local notation:70 a " ↦w* " l => ConLecheX86.Prove.Store.pointsToWords32 a l

/-! ## The heap: the owned buffer, its middle lent read-only -/

/-- Owned u32 cells lend read-only, cell by cell. -/
theorem lends_words32 (a : BitVec 64) (cs : List (BitVec 32)) :
    Lends (a ↦w* cs) (ConLecheX86.Prove.F9.pointsToWords32RO a cs) := by
  induction cs generalizing a with
  | nil =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil, ConLecheX86.Prove.F9.pointsToWords32RO_nil]
    exact Lends.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact Lends.sepConj (Lends.pointsTo32 _ _) (ih _)

theorem words32_noRO (a : BitVec 64) (vs : List (BitVec 32)) : SepProp.NoRO (a ↦w* vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

/-- The arena's 32-bit units (the engine's `↦₃₂*`) hold no read-only cell. -/
theorem units32_noRO (a : BitVec 64) (vs : List (BitVec 32)) : SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

/-- The store's cells hold no read-only cell. -/
theorem storeCells_noRO (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  simp only [StoreCells2, HotCellsApp2, HotCells]
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ |
    exact words32_noRO _ _ | exact units32_noRO _ _ | exact SepProp.NoRO.pointsTo32 _ _ |
    apply SepProp.NoRO.sepConj)

/-- The buffer `base[0..)` as `base[0..i)`, the middle `base[i..j)` and the rest. -/
theorem buf_split (base : BitVec 64) (cs : List (BitVec 32)) {i j : Nat} (hij : i ≤ j) (hj : j ≤ cs.length) :
    (base ↦w* cs) = ((base ↦w* cs.take i) ∗ (((base + BitVec.ofNat 64 (4 * i)) ↦w* (cs.drop i).take (j - i)) ∗
      ((base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * (j - i))) ↦w* (cs.drop i).drop (j - i)))) := by
  conv => lhs; rw [← List.take_append_drop i cs, ← List.take_append_drop (j - i) (cs.drop i)]
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, ConLecheX86.Prove.Store.pointsToWords32_append,
    List.length_take, List.length_take, List.length_drop, Nat.min_eq_left (by omega : i ≤ cs.length),
    Nat.min_eq_left (by omega : j - i ≤ cs.length - i)]

/-! ## Step 1: the lend -/

section Lend

variable [XHost]

/-- What the caller owns of `mk_app_n`'s cells: the middle, read-write. -/
def ownC {V : Tables2} (x : Args V) (t : MachineData) : SepProp := cellAt t ↦w* x.cs

/-- What the caller passes besides: the store's cells and `V`'s. -/
def qC (V : Tables2) (x : Args V) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi

/-- What the caller keeps of the post: `mkAppNC`'s, without the read-only cells. -/
def qC' (V : Tables2) (x : Args V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜mkAppNWF2 x.st t.regs.rdi.toBitVec.toNat (x.cs.map (·.toNat)) = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧
      StoreStep2 x.st st' x.img img' ∧ x.st.Ext st' ∧ LiveE st' s.regs.rax.toBitVec.toNat ∧ vi' = x.vi⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi')

omit [XHost] in
theorem post_keep2 {φ : Prop} {A B D : SepProp} : ⌜φ⌝ ∗ (A ∗ B ∗ D) ⊢ (⌜φ⌝ ∗ (A ∗ B)) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  rw [← sepConj_assoc A B D]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

/-- **The lent contract**: `mkAppNC V` with the middle cells owned by the caller. -/
theorem lent_meets {V : Tables2} {d : Nat} {e : Int64} (h : (mkAppNC V).Meets d e) :
    (lendC (mkAppNC V) ownC (qC V) (qC' V)).Meets d e :=
  meets_lend h ownC (fun x t => ConLecheX86.Prove.F9.pointsToWords32RO (cellAt t) x.cs) (qC V) (qC' V)
    (fun _ _ => lends_words32 _ _)
    (fun x t => by
      simp only [mkAppNC, qC]
      rw [sepConj_comm, sepConj_assoc]
      exact entails_refl _)
    (fun _ _ _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
      post_keep2)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (storeCells_noRO _ _ _) (V.noro _ _)))

end Lend

/-! ## The model: `mkAppNW` of the middle is `Red.mkAppRange`'s run -/

/-- **The model bridge**: a run of M3a's `mkAppNW` over `args[i..j)` is `Red.mkAppRange`'s, with the state's
other tables as they were. -/
theorem mkAppRange_of_W (args : Array Handle) : ∀ (n : Nat) {i j : Nat} {f h : Handle} {σ : RState}
    {st' : Store}, j - i = n → j ≤ args.size →
    mkAppNWF2 σ.store f ((args.toList.drop i).take (j - i)) = some (h, st') →
    Red.mkAppRangeF2 f args i j σ = .ok (h, { σ with store := st' }) := by
  intro n
  induction n with
  | zero =>
    intro i j f h σ st' hn _ hw
    rw [hn, List.take_zero] at hw
    simp only [mkAppNWF2, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [Red.mkAppRangeF2, dif_neg (by omega)]
    rfl
  | succ n ih =>
    intro i j f h σ st' hn hj hw
    have hi : i < args.size := by omega
    have hl : (args.toList.drop i).take (j - i) = args[i] :: (args.toList.drop (i + 1)).take (j - (i + 1)) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi), hn, List.take_succ_cons, Array.getElem_toList,
        show j - (i + 1) = n by omega]
    rw [hl] at hw
    simp only [mkAppNWF2] at hw
    split at hw
    · cases hw
    · rename_i fa st1 hmk
      rw [Red.mkAppRangeF2, dif_pos ⟨by omega, hi⟩]
      refine ConLecheX86.Link.RM.bindA_ok.2 ⟨fa, { σ with store := st1 }, ?_, ?_⟩
      · show Red.runW (fun st => st.internEC2 (.app f args[i])) σ = _
        exact ConLecheX86.Link.Red.runW_ok.2 ⟨st1, hmk, rfl⟩
      · exact ih (σ := { σ with store := st1 }) (by omega) hj hw

/-! ## Steps 2 and 3: the knot form -/

section Knot

variable [XHost]

/-- `mk_app_n` in the knot form over any view `V`. -/
def mkAppNKV (V : ConLecheX86.F2.Prove.F7.KView) (nm : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs V MA) :=
  ConLecheX86.F2.Prove.F7.rmC V { regs := MA.regs, res := resH, xcells := MA.xcells, xacc := MA.xacc, need := nm }
    (fun x _ _ => Red.mkAppRangeF2 x.f x.args x.i x.j) fuelTop

theorem mkAppNK_eq (W : ConLecheX86.F2.Prove.F7.KView) (nm : Nat) : mkAppNK W nm = mkAppNKV (ConLecheX86.F2.Prove.F7.KView.withEnv W) nm := rfl

/-- The middle of the buffer, `base[i..j)`. -/
def mid (a : MA) : List (BitVec 32) := (a.cs.drop a.i).take (a.j - a.i)

/-- The native's ghost at a knot call. -/
def argsOf (V : ConLecheX86.F2.Prove.F7.KView) (y : ConLecheX86.F2.Prove.F7.KArgs V MA) : Args V.T := ⟨y.σ.store, y.x.img, y.x.tv, mid y.a⟩

/-- What the native does not touch: the buffer's two outer parts, the environment's cells, the H area, the kept
tables, the knot's words. -/
def frameOf (V : ConLecheX86.F2.Prove.F7.KView) (y : ConLecheX86.F2.Prove.F7.KArgs V MA) : SepProp :=
  (y.a.base ↦w* y.a.cs.take y.a.i) ∗
    ((y.a.base + BitVec.ofNat 64 (4 * y.a.i) + BitVec.ofNat 64 (4 * (y.a.j - y.a.i))) ↦w*
      (y.a.cs.drop y.a.i).drop (y.a.j - y.a.i)) ∗
    V.envCells y.S y.B y.x.env ∗ ((y.S + 8192#64) ↦w* y.x.hs) ∗ V.keptCells y.S y.B y.x.kept ∗
    KnotWords y.S y.lim y.φ y.e

/-- The native's contract, lent and with the stack area. -/
abbrev natC (V : ConLecheX86.F2.Prove.F7.KView) (dg : Nat) : Contract (Args V.T × BitVec 64) :=
  withArea (lendC (mkAppNC V.T) ownC (qC V.T) (qC' V.T)) (dg + 32)

omit [XHost] in
theorem cellAt_eq {t : MachineData} {base : BitVec 64} {i : Nat} (hsi : t.regs.rsi.toBitVec = base)
    (hdx : t.regs.rdx.toBitVec.toNat = i) :
    t.regs.rsi.toBitVec + t.regs.rdx.toBitVec * 4#64 = base + BitVec.ofNat 64 (4 * i) := by
  rw [hsi, ← ConLecheX86.Prove.F9.ofNat_mul4, ← hdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The knot's memory is the native's plus the frame. -/
theorem pre_eq (V : ConLecheX86.F2.Prove.F7.KView) (nm dg : Nat) (y : ConLecheX86.F2.Prove.F7.KArgs V MA) (t : MachineData)
    (h14 : t.regs.r14.toBitVec = y.S) (h15 : t.regs.r15.toBitVec = y.B) (hsi : t.regs.rsi.toBitVec = y.a.base)
    (hdx : t.regs.rdx.toBitVec.toNat = y.a.i) (hij : y.a.i ≤ y.a.j) (hj : y.a.j ≤ y.a.cs.length) :
    (mkAppNKV V nm).pre y t = ((natC V dg).pre (argsOf V y, y.lo) t ∗ frameOf V y) := by
  simp only [mkAppNKV, ConLecheX86.F2.Prove.F7.rmC, natC, withArea, lendC, ownC, qC, argsOf, frameOf, mid, ConLecheX86.F2.Prove.F7.KCells, MA.xcells, cellAt,
    cellAt_eq hsi hdx, h14, h15]
  rw [buf_split y.a.base y.a.cs hij hj]
  simp only [sepConj_assoc]
  ac_nf

/-- The new image: the store's part and `T`'s replaced. -/
def imgOf (V : ConLecheX86.F2.Prove.F7.KView) (x : ConLecheX86.F2.Prove.F7.KImg V) (img' : StoreImg2) : ConLecheX86.F2.Prove.F7.KImg V := { x with img := img' }

omit [XHost] in
/-- The knot's memory at the return from the native's and the frame. -/
theorem post_eq (V : ConLecheX86.F2.Prove.F7.KView) (y : ConLecheX86.F2.Prove.F7.KArgs V MA) (t : MachineData) (img' : StoreImg2)
    (h14 : t.regs.r14.toBitVec = y.S) (h15 : t.regs.r15.toBitVec = y.B) (hsi : t.regs.rsi.toBitVec = y.a.base)
    (hdx : t.regs.rdx.toBitVec.toNat = y.a.i) (hij : y.a.i ≤ y.a.j) (hj : y.a.j ≤ y.a.cs.length) :
    (((cellAt t ↦w* mid y.a) ∗ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        V.T.cells t.regs.r14.toBitVec y.x.tv)) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
      frameOf V y =
    (ConLecheX86.F2.Prove.F7.KCells V y.S y.B (imgOf V y.x img') ∗ KnotWords y.S y.lim y.φ y.e ∗ MA.xcells y.a ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) := by
  simp only [frameOf, mid, ConLecheX86.F2.Prove.F7.KCells, imgOf, MA.xcells, cellAt, cellAt_eq hsi hdx, h14, h15]
  rw [buf_split y.a.base y.a.cs hij hj]
  simp only [sepConj_assoc]
  ac_nf

omit [XHost] in
theorem decode_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

omit [XHost] in
theorem mem_mid {a : MA} {c : BitVec 32} (hc : c ∈ mid a) : c ∈ a.cs :=
  List.mem_of_mem_drop (List.mem_of_mem_take hc)

/-- **`mk_app_n` meets the knot form over any view** wherever the native meets `mkAppNC V.T` with reservation
`dg + 32 ≤ nm`. -/
theorem mkAppNKV_of_meets {V : ConLecheX86.F2.Prove.F7.KView} {nm dg : Nat} (hroom : dg + 32 ≤ nm)
    (hc : (mkAppNC V.T).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n")) :
    (mkAppNKV V nm).Meets 0 (Kraken.Labels.label! "mk_app_n") := by
  refine Contract.Meets.refine (meets_area (lent_meets hc)) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hij, hj, _, hlf, hlc⟩, hrep, _, _, _, hneed⟩ := hargs
  obtain ⟨hka, hxa, harea⟩ := hacc
  refine ⟨(argsOf V y, y.lo), frameOf V y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    rw [pre_eq V nm dg y t.noMem h14 h15 hsi hdx hij hj]
    exact entails_refl _
  ·
    refine ⟨⟨hrep.1, hrep.2.1, ?_, ?_, ?_⟩, by simp only at hneed ⊢; omega⟩
    · show (y.σ.store.decodeE t.regs.rdi.toBitVec.toNat).isSome
      rw [hdi]; exact decode_of_live hrep.1.wf hlf
    · intro c hc
      exact decode_of_live hrep.1.wf (hlc c (mem_mid hc))
    · show (mid y.a).length = t.regs.rcx.toBitVec.toNat - t.regs.rdx.toBitVec.toNat
      simp only [mid, List.length_take, List.length_drop]
      rw [hcx, hdx]; omega
  ·
    refine ⟨⟨?_, ?_, ?_⟩, harea⟩
    · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hka.1
    · show V.T.acc t.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hka.2.1
    · show RdOK (t.regs.rsi.toBitVec + t.regs.rdx.toBitVec * 4#64) (4 * (mid y.a).length)
      rw [cellAt_eq hsi hdx]
      have hl : (mid y.a).length = y.a.j - y.a.i := by
        simp only [mid, List.length_take, List.length_drop]; omega
      rw [hl]
      exact RdOK.sub hxa (4 * y.a.i) (4 * (y.a.j - y.a.i)) (by omega)
  ·
    intro s
    simp only [withArea, lendC, ownC, qC', argsOf]
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    simp only [sepConj_pure_left_comm, sepConj_assoc]
    refine pure_elim fun ⟨hW, hok', hT', _, hstep, hext, hlive, hvi⟩ => ?_
    subst hvi
    have hrun : Red.mkAppRangeF2 y.a.f y.a.args y.a.i y.a.j y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' }) := by
      refine mkAppRange_of_W y.a.args _ rfl (by simp [MA.args]; omega) ?_
      simp only [MA.args, List.toList_toArray, ← List.map_drop, ← List.map_take]
      rw [← hdi]; exact hW
    have hkrep : ConLecheX86.F2.Prove.F7.KRep V y.fe (imgOf V y.x img') { y.σ with store := st' } :=
      ⟨hok', hT', V.env_step hrep.2.2.1 hrep.1 hext hstep, V.h_step hrep.2.2.2.1 hext,
        (by first
          | exact V.kept_step hrep.2.2.2.2 hrep.1 hext hstep
          | exact V.kept_step hrep.2.2.2.2 hext hstep)⟩
    have hgeom : ConLecheX86.F2.Prove.F7.KGeom V y.x (imgOf V y.x img') :=
      ⟨⟨hstep.1.len, hstep.1.top, hstep.1.tabs⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (imgOf V y.x img') (Entails.sepExists_right y.φ ?_)))
    have hm := post_eq V y t.noMem img' h14 h15 hsi hdx hij hj
    simp only [cellAt, sepConj_assoc] at hm
    rw [hm]
    exact pure_intro ⟨hrun, ⟨rfl, hlive⟩, hkrep, hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hstep.1.old⟩

theorem mkAppNK_of_native {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.mk_app_n k) {W : ConLecheX86.F2.Prove.F7.KView} {nm dg : Nat}
    (keep : TablesKeep2 W.T) (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (hroom : dg + 32 ≤ nm) (hdg : dg + 32 < 2 ^ 64) :
    (mkAppNK W nm).Meets 0 (Kraken.Labels.label! "mk_app_n") := by
  rw [mkAppNK_eq]
  exact mkAppNKV_of_meets hroom (F2.Prove.F5.MkAppN.mk_app_n_meets hk (ConLecheX86.F2.Prove.F7.KView.withEnv W).T keep hdg hmk)

end Knot

end ConLecheX86.F2.Prove.F5.MkAppNK

/-! Axiom guards. -/
