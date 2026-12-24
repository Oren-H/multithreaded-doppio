import ConLecheX86.F2.Again.Restart.Copy
import ConLecheX86.F2.Again.Restart.Calls
import ConLecheX86.F2.Again.Restart.Memo
import ConLecheX86.F2.Again.Restart.Nodes

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.F2.Flush.Rehash

namespace ConLecheX86.F2.Again.Restart

/-! ## The memory between the walks -/

/-- The reservation of 32 bytes: the pad, a callee's return cell, and what the callee itself may use. -/
theorem stack32 (r : BitVec 64) : memRegion (r - BitVec.ofNat 64 32) 32 = memRegion (r - 32#64) 16 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  have h1 := memRegion_split (r - 32#64) 16 16 (by lia)
  have h2 := memRegion_split (r - 16#64) 8 8 (by lia)
  rw [show r - 32#64 + BitVec.ofNat 64 16 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  rw [← h2]
  exact h1

/-- The words that stand in the state block at the entry get a name. -/
theorem open_entry {S r : BitVec 64} {ra : BitVec 64} {ws : List (BitVec 64)} {L M A R : SepProp} {m : Mem 64}
    (hm : m ⊨ (r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 32) 32 ∗ (((∃∗ vs : List (BitVec 64), ⌜vs.length = 512⌝ ∗ (S ↦₆₄* vs)) ∗ ((S + 57737216#64) ↦₆₄* ws) ∗ L ∗ M ∗ A) ∗ R)) :
    ∃ vs : List (BitVec 64), vs.length = 512 ∧
      m ⊨ (S ↦₆₄* vs) ∗ ((S + 57737216#64) ↦₆₄* ws) ∗ ((r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 32) 32 ∗ L ∗ M ∗ A ∗ R) := by
  obtain ⟨g, hg, hm⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hg
  obtain ⟨vs, hg⟩ := hg
  simp only [sepConj_assoc] at hg
  rw [sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hg
  refine ⟨vs, hg.1, Satisfies.mono ?_ ⟨g, hg.2, hm⟩⟩
  generalize S + 57737216#64 = C
  xent

/-- What the walks of the calls carry along untouched: the caller's return cell, the pad and the callee's stack, the state block's words but for the memo's, the copy, the units and the slots, and the
caller's own. -/
def Along (r ra S B : BitVec 64) (ws : List (BitVec 64)) (img0 : StoreImg2) (g0 : GenImg) (tb p0 s0 : BitVec 64) (A R : SepProp) : SepProp :=
  (r ↦₆₄ ra) ∗ memRegion (r - 8#64) 8 ∗ memRegion (r - 32#64) 16 ∗ StoreWords S img0 ∗ GenWords S g0 ∗ ((S + 2104#64) ↦₆₄ p0) ∗ ((S + 2048#64) ↦₆₄ s0) ∗ ((S + 384#64) ↦₆₄ tb) ∗
    ((S + 2144#64) ↦₆₄ B) ∗ ((S + 57737216#64) ↦₆₄* ws) ∗ A ∗ R

/-- Behind the copy: the state block's words are the reading's, the areas and the memo stand ready for the calls. -/
theorem open_mem {r ra S B : BitVec 64} {ws : List (BitVec 64)} {img0 : StoreImg2} {g0 : GenImg} {tb p0 s0 ib im : BitVec 64} {n : Nat} {A Rst L R : SepProp}
    (h : (S ↦₆₄* ws) ⊢ StateW S B img0 g0 tb p0 s0 ib im ∗ Rst) :
    (S ↦₆₄* ws) ∗ ((S + 57737216#64) ↦₆₄* ws) ∗ ((r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 32) 32 ∗ L ∗ memRegion ib n ∗ A ∗ R) ⊢
      CallMem (r - 16#64) (zeroWords S []) L (memRegion ib n ∗ (((S + 920#64) ↦₆₄ ib) ∗ ((S + 640#64) ↦₆₄ im) ∗ (Along r ra S B ws img0 g0 tb p0 s0 A (Rst ∗ R)))) := by
  refine entails_trans (sepConj_mono_left h) ?_
  rw [stack32]
  generalize hC : S + 57737216#64 = C
  unfold StateW CallMem Along
  rw [hC, show zeroWords S [] = emp from rfl, emp_sepConj]
  xent

theorem stack_front {r ra S B : BitVec 64} {ws : List (BitVec 64)} {img0 : StoreImg2} {g0 : GenImg} {tb p0 s0 ib im : BitVec 64} {n : Nat} {A R : SepProp} :
    memRegion ib n ∗ (((S + 920#64) ↦₆₄ ib) ∗ ((S + 640#64) ↦₆₄ im) ∗ (Along r ra S B ws img0 g0 tb p0 s0 A R)) =
      memRegion (r - 32#64) 16 ∗ (memRegion ib n ∗ (((S + 920#64) ↦₆₄ ib) ∗ ((S + 640#64) ↦₆₄ im) ∗ ((r ↦₆₄ ra) ∗ memRegion (r - 8#64) 8 ∗ StoreWords S img0 ∗ GenWords S g0 ∗ ((S + 2104#64) ↦₆₄ p0) ∗
        ((S + 2048#64) ↦₆₄ s0) ∗ ((S + 384#64) ↦₆₄ tb) ∗ ((S + 2144#64) ↦₆₄ B) ∗ ((S + 57737216#64) ↦₆₄* ws) ∗ A ∗ R))) := by
  unfold Along
  generalize S + 57737216#64 = C
  ac_rfl

/-- The areas that stay zero: all but the table of the bound variables. -/
abbrev keptAreas : List (Nat × Nat) := restartAreas.filter fun p => p.1 ≠ bvarOff

theorem done_perm : (dE ++ (dD ++ (dB ++ (dA ++ [])))).Perm ((3145728, 262144) :: keptAreas) := by decide

/-- The rest behind the calls. -/
def Behind (r S : BitVec 64) (ib im : BitVec 64) (n : Nat) (Rst R : SepProp) : SepProp :=
  memRegion (r - 8#64) 8 ∗ ((S + 920#64) ↦₆₄ ib) ∗ ((S + 640#64) ↦₆₄ im) ∗ (ib ↦₆₄* List.replicate (n / 8) 0#64) ∗ zeroWords S keptAreas ∗ Rst ∗ R

/-- The area of the bound variables' table, as its 65,536 cells. -/
theorem bvar_zero (a : BitVec 64) : (a ↦₆₄* List.replicate (262144 / 8) 0#64) = ConLecheX86.Prove.Store.pointsToWords32 a (List.replicate 65536 0#32) := by
  have h := zero_words_as_cells a 32768
  rw [show (262144 / 8 : Nat) = 32768 from by decide, h, show (2 * 32768 : Nat) = 65536 from by decide, store32_eq_heap32]

/-- Behind the calls: the table of the bound variables is taken out of the areas made zero, and the memory is as the last walk wants it. -/
theorem areas_done {r ra S B : BitVec 64} {ws : List (BitVec 64)} {img0 : StoreImg2} {g0 : GenImg} {tb p0 s0 ib im : BitVec 64} {n : Nat} {A Rst R : SepProp} (htb : tb = S + BitVec.ofNat 64 bvarOff) :
    CallMem (r - 16#64) (zeroWords S (dE ++ (dD ++ (dB ++ (dA ++ []))))) (anyAreas S [])
      ((ib ↦₆₄* List.replicate (n / 8) 0#64) ∗ (((S + 920#64) ↦₆₄ ib) ∗ ((S + 640#64) ↦₆₄ im) ∗ (Along r ra S B ws img0 g0 tb p0 s0 A (Rst ∗ R)))) ⊢
      memRegion (r - 16#64) 8 ∗ ((r ↦₆₄ ra) ∗ memRegion (r - 32#64) 16 ∗ NodesMem S B ws img0 g0 tb p0 s0 (List.replicate 65536 0#32) A (Behind r S ib im n Rst R)) := by
  rw [zeroWords_pick S done_perm, bvar_zero, show S + BitVec.ofNat 64 3145728 = tb from htb.symm]
  generalize hz : List.replicate 65536 0#32 = z
  generalize hC : S + 57737216#64 = C
  unfold CallMem Along NodesMem Behind BvarCells
  rw [hC, show anyAreas S [] = emp from rfl, emp_sepConj]
  xent

/-- At the return: the contract's post, the stack given back, and the caller's own. -/
theorem close_mem {r ra S B : BitVec 64} {ws : List (BitVec 64)} {img' : StoreImg2} {g' : GenImg} {tb p0 s0 ib im : BitVec 64} {n : Nat} {bv : List (BitVec 32)} {Rst R : SepProp} :
    memRegion (r - 16#64) 8 ∗ ((r ↦₆₄ ra) ∗ memRegion (r - 32#64) 16 ∗ NodesMem S B ws img' g' tb p0 s0 bv (StoreArrays B img' ∗ (g'.base ↦₆₄* g'.slots)) (Behind r S ib im n Rst R)) ⊢
      memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 32) 32 ∗
        (((StateW S B img' g' tb p0 s0 ib im ∗ Rst) ∗ ((S + 57737216#64) ↦₆₄* ws) ∗ zeroWords S keptAreas ∗ (ConLecheX86.Prove.Store.pointsToWords32 tb bv) ∗
          (ib ↦₆₄* List.replicate (n / 8) 0#64) ∗ StoreArrays B img' ∗ (g'.base ↦₆₄* g'.slots)) ∗ R) := by
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion r ra))) ?_
  rw [stack32]
  generalize hC : S + 57737216#64 = C
  unfold NodesMem Behind StateW BvarCells
  rw [hC]
  xent

/-! ## The routine -/

/-- Every area lies in the first 10,267,656,192 bytes behind `S`, is a multiple of 64 bytes long and begins at a multiple of 8. -/
theorem areas_in : ∀ p ∈ restartAreas, p.1 % 8 = 0 ∧ p.2 % 64 = 0 ∧ 64 ≤ p.2 ∧ p.1 + p.2 ≤ 10267656192 := by decide

/-- A block of the text behind the part `A`: where it stands and where it ends. -/
theorem part_at {A b : Program} {k : Nat} [XHost] (h : XInfixAt (A ++ b) k) : XInfixAt A k ∧ XInfixAt b (k + A.length) ∧ k + A.length + b.length = k + (A ++ b).length :=
  ⟨infix_append_left h, infix_append_right h, by rw [List.length_append, Nat.add_assoc]⟩

variable [XHost]

theorem areasOK {S : BitVec 64} (hal : S.toNat % 8 = 0) (hS : S.toNat + 10267656192 ≤ 2 ^ 64) (hacc : ∀ p ∈ restartAreas, WrOK (S + BitVec.ofNat 64 p.1) p.2) :
    ∀ p ∈ restartAreas, AreaOK (S + BitVec.ofNat 64 p.1) p.2 := by
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := areas_in p hp
  have e : (S + BitVec.ofNat 64 p.1).toNat = S.toNat + p.1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := p.1) (by lia), Nat.mod_eq_of_lt (by lia)]
  exact ⟨by rw [e]; lia, h2, h3, by lia, by rw [e]; lia, hacc p hp⟩

set_option maxHeartbeats 1000000 in
theorem restart_meets_code {k : Nat} (hk : XInfixAt codeRestart k) (hz : ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen"))
    (hza : zaC.Meets 16 (Kraken.Labels.label! "cap_zero_again"))
    (hu : capUnresolveC.Meets 0 (Kraken.Labels.label! "cap_unresolve")) (hr : ConLecheX86.F2.Flush.Rehash.capRehashC2.Meets 16 (Kraken.Labels.label! "cap_rehash")) :
    capRestartC.Meets 32 (Kraken.Labels.label! "cap_restart") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide : 32 ≤ 2 ^ 64) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  obtain ⟨h14, h15, hwl, hp0, hs0, hent, hS8, hSn, htb, hlen, hn64, hn1, hib8, hibn, hok, hzero, htiled, htop, hsmall, hmarks, hhalves, hsame, -, -, happ, hlam, hpi, hgen⟩ := hargs
  obtain ⟨hwS, hrC, hareas, hwib, haccS, haccG⟩ := hacc
  have hA := areasOK hS8 hSn hareas
  have hib : AreaOK x.ib x.n := ⟨hib8, hn64, hn1, by have := x.ib.isLt; have := hlen; have := (((x.im >>> 4) + 1#64) <<< 4).isLt; lia, hibn, hwib⟩
  have hwT : WrOK x.tb 262144 := by rw [htb]; exact hareas (bvarOff, 262144) (by decide)
  obtain ⟨q7, pF, -⟩ := part_at (show XInfixAt (_ ++ zF) k from hk)
  obtain ⟨q6, pE, eE⟩ := part_at (show XInfixAt (_ ++ zE) k from q7)
  obtain ⟨q5, pD, eD⟩ := part_at (show XInfixAt (_ ++ zD) k from q6)
  obtain ⟨q4, pC, eC⟩ := part_at (show XInfixAt (_ ++ zC) k from q5)
  obtain ⟨q3, pB, eB⟩ := part_at (show XInfixAt (_ ++ zB) k from q4)
  obtain ⟨q2, pA, eA⟩ := part_at (show XInfixAt (_ ++ zA) k from q3)
  obtain ⟨vs, hvs, hm0⟩ := open_entry (S := x.S) (ws := x.ws) (L := anyAreas x.S restartAreas) (M := memRegion x.ib x.n) (A := StoreArrays x.B x.img ∗ (x.g.base ↦₆₄* x.g.slots)) (R := R) hmem
  have H : NodesOK x.S x.B x.ws x.st (wide x.st x.img0) x.g0 x.img x.g x.tb x.p0 x.s0 :=
    ⟨hwl, hp0, hs0, wide_imgs hok, ⟨hzero.lg_app, hzero.lg_lam, hzero.lg_pi, hzero.lg_gen, hzero.al_app, hzero.al_lam, hzero.al_pi, hzero.al_gen, hzero.wrap_app, hzero.wrap_lam, hzero.wrap_pi, hzero.wrap_gen⟩,
       htiled, htop, hsmall, hmarks, hhalves, hsame, happ, hlam, hpi, hgen, hwS, hrC, hwT, wide_acc haccS hok.1, haccS.2.1, haccG⟩
  rw [← h14] at hm0
  refine copy_walk q2 rfl x.ws vs hwl hvs _ t hdf (by rw [h14]; exact hwS) (by rw [h14]; exact hrC) _ hm0 (fun s0 hs0' => ?_)
  rw [h14]
  refine wpS_conseq (M' := Satisfies _) (fun m hm => Satisfies.mono (open_mem hent) hm) ?_
  rw [areas_eq] at hA ⊢
  refine zA_walk pA eA hz hs0' hal hstk h14 hA (fun s1 hs1 hA1 => ?_)
  rw [stack_front]
  refine zB_walk pB eB hz hza hs1 hal hstk h14 hA1 (fun s2 hs2 hA2 => ?_)
  rw [← stack_front]
  refine zC_walk pC eC hz hs2 hal hstk h14 (RdOK.of_wr hwS) hib hlen (fun s3 hs3 => ?_)
  refine zD_walk pD eD hz hs3 hal hstk h14 hA2 (fun s4 hs4 hA4 => ?_)
  refine zE_walk pE eE hz hs4 hal hstk h14 hA4 (fun s5 hs5 _ => ?_)
  refine wpS_conseq (M' := Satisfies _) (fun m hm => Satisfies.mono (entails_trans (areas_done htb) (Entails.of_eq (by rw [← nodesMem_wide _ _ _ x.st x.img0]))) hm) ?_
  refine zF_walk pF hu hr hs5 hal hstk h14 h15 H (fun s' img1 g' bv hsp hdf' hsaved hfacts hm => ?_)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hfacts
  obtain ⟨u1, u2⟩ := unwide_imgs hok f1 f2
  rw [← nodesMem_unwide _ _ _ x.img0] at hm
  generalize hi : unwide x.img0 img1 = img' at u1 u2 hm
  have hfacts : GenImgsOK2 x.st img' g' ∧ Grow2 x.img0 img' ∧ (∀ j, x.st.top ≤ j → img'.us.getD j 0 = x.img.us.getD j 0) ∧ SameHot x.img0.tapp img'.tapp ∧ SameHot x.img0.tlam img'.tlam ∧
      SameHot x.img0.tpi img'.tpi ∧ SameGen x.g0 g' ∧ img'.top = x.img0.top ∧ img'.limit = x.img0.limit ∧ BvarOK x.st ⟨x.tb, bv⟩ := by
    subst hi; exact ⟨u1, u2, f3, f4, f5, f6, f7, f8, f9, f10⟩
  refine Or.inl ⟨rfl, ⟨hsp, hdf', hsaved, ?_⟩, Kept.intro, trivial⟩
  apply sysv_ret_mem (by decide)
  refine Satisfies.mono (entails_trans close_mem (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_)))) hm
  show _ ⊢ ∃∗ img' : StoreImg2, ∃∗ g' : GenImg, ∃∗ bv : List (BitVec 32), _
  refine entails_trans ?_ (sepExists_intro img')
  refine entails_trans ?_ (sepExists_intro g')
  refine entails_trans ?_ (sepExists_intro bv)
  exact Entails.pure_right hfacts (entails_refl _)

end ConLecheX86.F2.Again.Restart
