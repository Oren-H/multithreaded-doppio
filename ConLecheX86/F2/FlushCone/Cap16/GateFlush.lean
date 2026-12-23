import ConLecheX86.F2.FlushCone.Cap16.PartEnvGate
import ConLecheX86.F2.FlushCone.Cap16.PromoteBvarCM
import ConLecheX86.F2.FlushCone.Cap16.PromoteInst
import ConLecheX86.F2.Prove.F9.FlushInstTheM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg kindOf u32At)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM theFlushCM DeclFacts2)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.F2.Prove.Cap16.Part119 (M2Pure)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)

namespace ConLecheX86.F2.Prove.Cap16.GateFlush

def LaidAll (E : EnvT) (e : EnvImg) : Prop :=
  ∀ (k : Nat) (c : CInfoH) (o : Nat), E.consts[k]? = some c → e.off[k]? = some o →
    ConLecheX86.Prove.Env.Laid.LaidOut e.ews o c

def Thm0 (e : EnvImg) : Prop :=
  ∀ (k o : Nat), e.off[k]? = some o → kindOf e.ews o = 3 → u32At e.ews (o + 2) 1 = 0

theorem gate_of_rep {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {P : Nat}
    (hR : EnvRep st (EnvV.ofT E wk) img e) (hlaid : LaidAll E e) (hw0 : u32At e.ews 0 0 = 0)
    (hthm0 : Thm0 e) (hfit : ConLecheX86.Prove.Env.EnvFit e) (hP : 1 ≤ P)
    (hname : ∀ (k : Nat) (c : CInfoH), E.consts[k]? = some c → c.cv.name < P) :
    ConLecheX86.Prove.Cap16.EnvGate.EnvFactsG E e P where
  tails_in k c o hc ho := (ConLecheX86.Prove.Cap16.EnvGate.laidOut_tails (hlaid k c o hc ho)).1
  fire_at k o ho := by
    obtain ⟨c, hc⟩ := ConLecheX86.F2.Prove.Cap16.EnvGate.const_of_off hR ho
    exact (ConLecheX86.Prove.Cap16.EnvGate.laidOut_tails (hlaid k c o hc ho)).2
  env_word0 := hw0
  env_fit := hfit
  name_low := hname
  thm_word k o ho hk := by
    rw [hthm0 k o ho hk]
    omega
  fire_named k o ho := by
    obtain ⟨c, hc⟩ := ConLecheX86.F2.Prove.Cap16.EnvGate.const_of_off hR ho
    exact (hlaid k c o hc ho).2.2

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

theorem rep_at (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) (hI : (ICM M F11 Front Lw L).Inv s g) :
    EnvRep s.rs.store (EnvV.ofT s.env s.wk) g.w.img g.w.env :=
  hI.1.2.2.1.rep

theorem hgate_cm
    (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L))
    (hlaid : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (ICM M F11 Front Lw L).Inv s g →
      LaidAll s.env g.w.env)
    (hw0 : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (ICM M F11 Front Lw L).Inv s g →
      u32At g.w.env.ews 0 0 = 0)
    (hthm0 : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (ICM M F11 Front Lw L).Inv s g →
      Thm0 g.w.env)
    (hname : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) img' g',
      (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      M2Pure (bvarViewCM M F11 Front Lw L) RV S B s g img' g' →
      ∀ (k : Nat) (c : CInfoH), s.env.consts[k]? = some c → c.cv.name < g.o.2.scrBase.toNat) :
    ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) img' g',
      (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      M2Pure (bvarViewCM M F11 Front Lw L) RV S B s g img' g' →
      ConLecheX86.Prove.Cap16.EnvGate.EnvFactsG s.env g.w.env g.o.2.scrBase.toNat := by
  intro S B s g img' g' hT hI hM
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  have h1 : 1 ≤ g.o.2.promoTop.toNat := hT'.pos
  have h2 : g.o.2.promoTop.toNat ≤ g.o.2.scrBase.toNat := hT'.pt_sb
  have hfit : ConLecheX86.Prove.Env.EnvFit g.w.env := hT'.env_fit
  exact gate_of_rep (rep_at M F11 Front Lw L s g hI) (hlaid s g hI) (hw0 s g hI) (hthm0 s g hI) hfit
    (Nat.le_trans h1 h2) (hname S B s g img' g' hT hI hM)

theorem hgate_cm_rep
    (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L))
    (hname : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) img' g',
      (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      M2Pure (bvarViewCM M F11 Front Lw L) RV S B s g img' g' →
      ∀ (k : Nat) (c : CInfoH), s.env.consts[k]? = some c → c.cv.name < g.o.2.scrBase.toNat) :
    ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) img' g',
      (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      M2Pure (bvarViewCM M F11 Front Lw L) RV S B s g img' g' →
      ConLecheX86.Prove.Cap16.EnvGate.EnvFactsG s.env g.w.env g.o.2.scrBase.toNat :=
  hgate_cm M F11 Front Lw L DF RV
    (fun s g hI => (rep_at M F11 Front Lw L s g hI).laid)
    (fun s g hI => (rep_at M F11 Front Lw L s g hI).w0)
    (fun s g hI => (rep_at M F11 Front Lw L s g hI).thm0) hname

/-- **`hgate`, closed**, for every rehash view `RV`: `name_low` is the flush tiling's `names_low` at the promotion
top, weakened to the scratch base by `TiledW.pt_sb`. -/
theorem hgate_cm_closed
    (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L)) :
    ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) img' g',
      (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      M2Pure (bvarViewCM M F11 Front Lw L) RV S B s g img' g' →
      ConLecheX86.Prove.Cap16.EnvGate.EnvFactsG s.env g.w.env g.o.2.scrBase.toNat :=
  hgate_cm_rep M F11 Front Lw L DF RV (fun _ _ s g _ _ hT _ _ k c hc => by
    have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
    have h1 : c.cv.name < g.o.2.promoTop.toNat := hT'.names_low k c hc
    have h2 : g.o.2.promoTop.toNat ≤ g.o.2.scrBase.toNat := hT'.pt_sb
    exact Nat.lt_of_lt_of_le h1 h2)

end

end ConLecheX86.F2.Prove.Cap16.GateFlush
