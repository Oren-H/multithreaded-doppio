import ConLecheX86.F2.Again.RetryBack
import ConLecheX86.F2.Again.KeptOn
import ConLecheX86.F2.Again.NarrowStart

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Entries
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE frontPure)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Compose.PinsM (ERec2)

namespace ConLecheX86.F2.Again
open Narrow

theorem start_narrow [X : XHost] {code ro : Program} {k0 k1 : Nat} {x : CallArgs} (hX : FoldHostOK X code ro k0 k1 x) (hel : ElOK x) (hs : SliceOk x.work x.wlen) {q q' : FrontGhost (MMi x).I}
    (hw : SameWitness q q') (hI : StoreImgOK2 (storeAt x q) (imgAt x q))
    (hP : Placed x q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length (viewImg x q.g0).img.us.length (viewImg x q.g0).hs.length)
    (hq : frontPure (MMi x).I x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) q') (hE : ERec2 x q'.g0) {hT : Heap}
    (hb : (frontBody x q' (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64)).holds hT)
    (hreg : ∀ y c, hT.phys y = some c → RegionCell code ro k0 k1 x y c) :
    exactly hT ⊢ @StartAt (X.narrow (part x q)) x ∗ anyHeap := by
  have hP' : Placed x q'.d.db q'.d.dw.length q'.d.bb q'.d.bw.length q'.ob q'.os.length (viewImg x q'.g0).img.us.length (viewImg x q'.g0).hs.length := by
    have h1 : (viewImg x q'.g0).img.us.length = (viewImg x q.g0).img.us.length := hw.us
    have h2 : (viewImg x q'.g0).hs.length = (viewImg x q.g0).hs.length := congrArg List.length hw.hs
    rw [h1, h2, hw.d, hw.ob, hw.os]; exact hP
  obtain ⟨q2, -, ⟨rfl, -⟩, hI2, hV⟩ := narrow_view (X1 := X) hX hel hs hreg (E1 := fun p => p = q' ∧ ERec2 x p.g0) (E2 := fun Y p => @ERec2 Y x p.g0) (fun p h => h.2) (fun p h => h.1 ▸ hP')
    (fun p h => h.2) (by
      rintro _ rfl
      rw [sepExists_sepConj]
      refine ⟨q', ?_⟩
      dsimp only
      unfold ViewAt FrontAtQ
      rw [sepConj_assoc, sepConj_assoc, pure_sepConj]
      refine ⟨⟨hq, rfl, hE⟩, ?_⟩
      have h1 := beside_any (frontBody x q' _ _) _ hb
      unfold frontBody at h1
      rw [sepConj_assoc] at h1
      exact h1)
  have ht : (imgAt x q2).top = (imgAt x q).top := by
    have e : storeAt x q2 = storeAt x q := by unfold storeAt; rw [hw.st]
    rw [show (imgAt x q2).top = (storeAt x q2).top from hI2.top, hI.top, e]
  rw [← may_same hw ht]
  refine entails_trans hV (sepConj_mono_left ?_)
  unfold ViewAt StartAt
  exact sepConj_mono_left (fun _ hh => ⟨_, hh⟩)

end ConLecheX86.F2.Again
