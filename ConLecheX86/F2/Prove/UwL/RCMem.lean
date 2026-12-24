import ConLecheX86.F2.Prove.UwL.RCBase
import ConLecheX86.F2.Prove.UwL.RCCounts

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

noncomputable section

variable [XHost] {W : KView}

/-! ## The counts' table -/

/-- The knot's cells without the arena, the environment's table and the counts' table. -/
def KRestC (hs : W.Stk) (S : BitVec 64) (B : BitVec 64) (y : KImg (KView.withEnv W)) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 y.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 y.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (y.img.limit - 3)) ∗
    HotCellsApp2 S y.img.tapp ∗ ConLecheX86.Prove.Store.HotCellsLam2 S y.img.tlam ∗ ConLecheX86.Prove.Store.HotCellsPi2 S y.img.tpi ∗
    W.T.cells S y.tv ∗
    (((S + 1256#64) ↦₆₄ (y.env.eb + BitVec.ofNat 64 (8 * y.env.et))) ∗
      ((S + 1264#64) ↦₆₄ (y.env.eb + BitVec.ofNat 64 (8 * y.env.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 y.env.n) ∗ ((S + 544#64) ↦₆₄ (y.env.rb + BitVec.ofNat 64 (8 * y.env.rt))) ∗
      ((S + 1392#64) ↦₆₄ y.env.rb) ∗ ((S + 1400#64) ↦₆₄ y.env.ob) ∗ ((S + 1448#64) ↦₆₄ y.env.mb) ∗
      (y.env.ob ↦₆₄* y.env.ows) ∗ (y.env.mb ↦₆₄* y.env.mws) ∗ (y.env.rb ↦₆₄* y.env.rws)) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) y.hs ∗ hs.restC S B y.kept

theorem kcells_cntE (hs : W.Stk) (S B : BitVec 64) (y : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B y =
      X86WP.Heap.pointsToWords32 B y.img.us ∗ (((S + 1248#64) ↦₆₄ y.env.eb) ∗ ((y.env.eb ↦₆₄* y.env.ews) ∗
        (KRestC hs S B y ∗ (cntAt S ↦₆₄* hs.words y)))) := by
  rw [hs.kcells_cnt]
  simp only [KView.Stk.kRestC, KRestC, StoreCells2, ConLecheX86.Prove.Env.EnvCells, sepConj_assoc]
  ac_rfl

theorem kRestC_set (hs : W.Stk) (S B : BitVec 64) (y : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : KRestC hs S B (hs.setWords y ws) = KRestC hs S B y := by
  unfold KRestC
  rw [show hs.restC S B (hs.setWords y ws).kept = hs.restC S B y.kept from hs.restC_set S B y.kept ws]
  rfl

variable (x : KArgs (KView.withEnv W) HDL) (R : SepProp) (ra : Int64) (t : MachineData)

/-- Mode W beside the word `j` of the counts. -/
def WRest (hs : W.Stk) (y : KImg (KView.withEnv W)) (φ : Nat) (A : List Handle) (b : BitVec 64) (j : Nat) : SepProp :=
  cntRest (cntAt x.S) (hs.words y) j ∗ (KRestC hs x.S x.B y ∗ (TailFr ra t (b + 1104#64) ∗ (KnotWords x.S x.lim φ x.e ∗
    (memRegion x.lo (b.toNat - x.lo.toNat) ∗ (memRegion b (1024 - 4 * A.length) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (b + BitVec.ofNat 64 (1024 - 4 * A.length)) (A.map (BitVec.ofNat 32)) ∗ (memRegion (b + 1024#64) 80 ∗ R)))))))

omit [XHost] in
theorem cnt_addr {S A : BitVec 64} {j : Nat} (hA : S + BitVec.ofNat 64 (8 * j) = A) :
    cntAt S + BitVec.ofNat 64 (8 * j) = A + 2785280#64 ∧ cntAt S + BitVec.ofNat 64 (8 * j) + 4#64 = A + 2785284#64 := by
  subst hA; rw [cntAt_eq]; constructor <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **Mode W with a word of the counts apart.** -/
theorem memW_open (hs : W.Stk) (g : St (KView.withEnv W)) (L : List Handle) (b : BitVec 64) {j : Nat} (hj : j < (hs.words g.x).length) {A : BitVec 64}
    (hA : x.S + BitVec.ofNat 64 (8 * j) = A) :
    MemW x R ra t g L b = X86WP.Heap.pointsToWords32 x.B g.x.img.us ∗ (((x.S + 1248#64) ↦₆₄ g.x.env.eb) ∗ ((g.x.env.eb ↦₆₄* g.x.env.ews) ∗
      (((A + 2785280#64) ↦₃₂ ((hs.words g.x).getD j 0#64).extractLsb' 0 32) ∗ (((A + 2785284#64) ↦₃₂ ((hs.words g.x).getD j 0#64).extractLsb' 32 32) ∗
        WRest x R ra t hs g.x g.φ L b j)))) := by
  obtain ⟨h1, h2⟩ := cnt_addr hA
  simp only [MemW, WRest, Knot, kcells_cntE hs]
  rw [cnt_open (cntAt x.S) (hs.words g.x) j hj, h2, h1]
  simp only [sepConj_assoc]
  ac_rfl

/-- **The same with another word there.** -/
theorem memW_close (hs : W.Stk) (σ : RState) (y : KImg (KView.withEnv W)) (φ : Nat) (L : List Handle) (b : BitVec 64) {j : Nat} (hj : j < (hs.words y).length)
    {A : BitVec 64} (hA : x.S + BitVec.ofNat 64 (8 * j) = A) (v : BitVec 64) :
    MemW x R ra t ⟨σ, hs.setWords y ((hs.words y).set j v), φ⟩ L b =
      X86WP.Heap.pointsToWords32 x.B y.img.us ∗ (((x.S + 1248#64) ↦₆₄ y.env.eb) ∗ ((y.env.eb ↦₆₄* y.env.ews) ∗
        (((A + 2785280#64) ↦₃₂ v.extractLsb' 0 32) ∗ (((A + 2785284#64) ↦₃₂ v.extractLsb' 32 32) ∗ WRest x R ra t hs y φ L b j)))) := by
  obtain ⟨h1, h2⟩ := cnt_addr hA
  simp only [MemW, WRest, Knot, kcells_cntE hs, kRestC_set, hs.words_setWords]
  rw [cnt_close (cntAt x.S) (hs.words y) j hj v, h2, h1]
  rw [show (hs.setWords y ((hs.words y).set j v)).img = y.img from rfl, show (hs.setWords y ((hs.words y).set j v)).env = y.env from rfl]
  simp only [sepConj_assoc]
  ac_rfl

/-! ## The walk's bytes given back -/

theorem memW_back (g : St (KView.withEnv W)) (L : List Handle) (b : BitVec 64) (hL : 4 * L.length ≤ 1024) :
    MemW x R ra t g L b ⊢ MemW x R ra t g [] b := by
  have hs := memRegion_split b (1024 - 4 * L.length) (4 * L.length) (by lia)
  rw [show 1024 - 4 * L.length + 4 * L.length = 1024 by lia] at hs
  have hw := words32_region (b + BitVec.ofNat 64 (1024 - 4 * L.length)) (L.map (BitVec.ofNat 32)) (by rw [List.length_map]; lia)
  rw [List.length_map] at hw
  simp only [MemW, List.length_nil, Nat.mul_zero, Nat.sub_zero, List.map_nil, ConLecheX86.Prove.Store.pointsToWords32_nil, emp_sepConj]
  rw [hs, sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hw)))

/-! ## The frame shrunk -/

/-- What stays apart when the frame shrinks: `b` the stack pointer of mode W. -/
def GoRest (y : KImg (KView.withEnv W)) (L : List Handle) (b : BitVec 64) : SepProp :=
  TailFr ra t (b + 1104#64) ∗ (KRest (KView.withEnv W) x.S x.B y ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ (((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
    (memRegion x.lo (b.toNat - x.lo.toNat) ∗ (memRegion b (1024 - 4 * L.length) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (b + BitVec.ofNat 64 (1024 - 4 * L.length)) (L.map (BitVec.ofNat 32)) ∗
        (memRegion (b + 1024#64) 24 ∗ (memRegion (b + 1056#64) 48 ∗ R))))))))

theorem memW_go (g : St (KView.withEnv W)) (L : List Handle) (b : BitVec 64) :
    MemW x R ra t g L b = X86WP.Heap.pointsToWords32 x.B g.x.img.us ∗ (((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 g.φ) ∗
      (memRegion (b + 1048#64) 8 ∗ GoRest x R ra t g.x L b)) := by
  have e1 := memRegion_split (b + 1024#64) 24 56 (by lia)
  have e2 := memRegion_split (b + 1048#64) 8 48 (by lia)
  rw [show b + 1024#64 + BitVec.ofNat 64 24 = b + 1048#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (24 + 56 : Nat) = 80 from rfl] at e1
  rw [show b + 1048#64 + BitVec.ofNat 64 8 = b + 1056#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (8 + 48 : Nat) = 56 from rfl] at e2
  simp only [MemW, GoRest, Knot, kcells_split, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
  rw [e1, e2]
  simp only [sepConj_assoc]
  ac_rfl

omit [XHost] in
/-- Two regions, one behind the other, from `lo`. -/
theorem region_cut {lo X : BitVec 64} {n : Nat} (h1 : lo.toNat ≤ X.toNat) (h2 : X.toNat + n ≤ 2 ^ 64) :
    memRegion lo (X.toNat - lo.toNat) ∗ memRegion X n = memRegion lo (X.toNat + n - lo.toNat) := by
  have hs := memRegion_split lo (X.toNat - lo.toNat) n (by lia)
  rw [show X.toNat - lo.toNat + n = X.toNat + n - lo.toNat by lia] at hs
  have e : lo + BitVec.ofNat 64 (X.toNat - lo.toNat) = X := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := X.isLt
    lia
  rw [e] at hs
  exact hs.symm

omit [XHost] in
theorem region_move {lo A P : BitVec 64} {a p : Nat} (h1 : lo.toNat ≤ A.toNat) (h2 : lo.toNat ≤ P.toNat) (h3 : A.toNat + a = P.toNat + p)
    (h4 : A.toNat + a ≤ 2 ^ 64) :
    memRegion lo (A.toNat - lo.toNat) ∗ memRegion A a = memRegion lo (P.toNat - lo.toNat) ∗ memRegion P p := by
  rw [region_cut h1 h4, region_cut (n := p) h2 (by lia), h3]

theorem memL_go (g : St (KView.withEnv W)) (L : List Handle) (b p : BitVec 64) (hd : Handle) (hL : 4 * L.length ≤ 1024) (hlo : x.lo.toNat ≤ b.toNat)
    (hb : b.toNat + 1104 ≤ 2 ^ 64) (hp : p.toNat + 80 + bufSz L.length = b.toNat + 1104) :
    MemL x R ra t g L.length (Args L (b + 1104#64)) (some hd) (b + 1104#64) p =
      X86WP.Heap.pointsToWords32 x.B g.x.img.us ∗ (((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 g.φ) ∗
        (((b + 1048#64) ↦₆₄ BitVec.ofNat 64 hd) ∗ GoRest x R ra t g.x L b)) := by
  have hge := bufSz_ge L.length
  have hbs : bufSz L.length ≤ 1024 := by unfold bufSz; lia
  have hm := region_move (lo := x.lo) (A := b) (P := p) (a := 1024 - 4 * L.length) (p := bufSz L.length - 4 * L.length) hlo (by lia) (by lia) (by lia)
  have e3 : b + 1104#64 - 80#64 - BitVec.ofNat 64 (4 * L.length) = b + BitVec.ofNat 64 (1024 - 4 * L.length) := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [MemL, GoRest, Knot, Args, LCell, kcells_split, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.F7.TowerCell]
  rw [e3, show b + 1104#64 - 80#64 = b + 1024#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b + 1104#64 - 56#64 = b + 1048#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 1104#64 - 48#64 = b + 1056#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e4 : ∀ X Y : SepProp, X ∗ (memRegion x.lo (b.toNat - x.lo.toNat) ∗ (memRegion b (1024 - 4 * L.length) ∗ Y)) =
      X ∗ (memRegion x.lo (p.toNat - x.lo.toNat) ∗ (memRegion p (bufSz L.length - 4 * L.length) ∗ Y)) := by
    intro X Y; rw [← sepConj_assoc (memRegion x.lo _), hm, sepConj_assoc]
  rw [e4]
  simp only [sepConj_assoc]
  ac_rfl

end

end ConLecheX86.F2.Prove.UwL
