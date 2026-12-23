import ConLecheX86.F2.Prove.F7.StructEtaFullEntryA
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.StructEtaFullCounts ConLecheX86.Prove.F7.StructEtaFullSuffix

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructEtaFull

open Lean Elab Tactic Meta in
elab "w121_cut_close " h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let lctx ← getLCtx
  let some hd := lctx.findFromUserName? h.getId | throwError "w121_cut_close: no hypothesis {h.getId}"
  let mut fvs : Array FVarId := #[]
  for d in lctx do
    if d.isImplementationDetail || d.fvarId == hd.fvarId then continue
    fvs := fvs.push d.fvarId
  let (_, g') ← g.revert fvs (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  replaceMainGoal [g']
  evalTactic (← `(tactic| exact $h))

theorem const_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h c us : Nat}
    (hv : st.viewE? h = some (.const c us)) : h + 4 ≤ img.us.length := by
  have hn := F2.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have h1 := hok.wf2.span h ent hent
  have h3 := hok.wf2.top_le
  have h5 := hok.arena.len
  rw [hev] at h1
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at h1
  simp only [Handle] at h1 h3 h5 ⊢
  omega

set_option linter.unusedVariables false in
/-- The goal of `r_entry_pf` after whnf's return (`case hret`, the second knot call), with every hypothesis of that point bound in order. -/
def r_entry_G2 : Prop :=
  ∀ [r_entry_g2_i0 :
      XHost],
  ∀ (W :
      KView),
  ∀ (K :
      EnvV → Nat → Bool → KnotH),
  ∀ {k :
      Nat},
  ∀ (hk :
      XInfixAt code k),
  ∀ (n :
      Nat),
  ∀ (hK :
      KnotMeets W.withEnv K n),
  ∀ (hSL :
      F5.Spine.spineLenC2.Meets 0 (Kraken.label! "spine_len")),
  ∀ (hEF :
      Env.envFindC.Meets 0 (Kraken.label! "env_find")),
  ∀ (hET :
      Env.envFindTableC.Meets 0 (Kraken.label! "env_find_table")),
  ∀ (x :
      KArgs W.withEnv HHD),
  ∀ (R :
      SepProp),
  ∀ (ra :
      Int64),
  ∀ (t :
      MachineData),
  ∀ (s :
      MachineData),
  ∀ (m :
      DataMem),
  ∀ (hmem :
      m ⊨
        s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (KCells W.withEnv x.S x.B x.x ∗
              KnotWords x.S x.lim x.φ x.e ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
            R),
  ∀ (hsp :
      s.regs.rsp = t.regs.rsp),
  ∀ (hsaved :
      Kraken.X64.SysV.SavedRegs t s),
  ∀ (hdf :
      s.df = false),
  ∀ (hkept :
      Kept t s),
  ∀ (hal :
      s.regs.rsp.toBitVec.toNat % 16 = 8),
  ∀ (h14 :
      s.regs.r14.toBitVec = x.S),
  ∀ (h15 :
      s.regs.r15.toBitVec = x.B),
  ∀ (hdi :
      s.regs.rdi.toBitVec.toNat = x.a.a),
  ∀ (hsi :
      s.regs.rsi.toBitVec.toNat = x.a.b),
  ∀ (hdx :
      s.regs.rdx.toBitVec.toNat = x.a.d),
  ∀ (hla :
      LiveE x.σ.store x.a.a),
  ∀ (hlb :
      LiveE x.σ.store x.a.b),
  ∀ (hrep :
      KRep W.withEnv x.fe x.x x.σ),
  ∀ (hφn :
      x.φ ≤ n),
  ∀ (hφt :
      x.φ ≤ fuelTop),
  ∀ (hlim :
      x.lo.toNat + cStackSlack ≤ x.lim.toNat),
  ∀ (hacc :
      KAcc W.withEnv x.S x.B x.x),
  ∀ (harea :
      StackArea x.lo s.regs.rsp.toBitVec),
  ∀ (ha32 :
      x.a.a < 2 ^ 32),
  ∀ (hb32 :
      x.a.b < 2 ^ 32),
  ∀ (hcs :
      cStackSlack = 1048576),
  ∀ (hSw :
      WrOK s.regs.r14.toBitVec 4096),
  ∀ (hg :
      s.regs.rsp.toBitVec.ult x.lim = false),
  ∀ (hge :
      x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat),
  ∀ (h104 :
      x.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat),
  ∀ (h112 :
      x.lo.toNat + 112 ≤ s.regs.rsp.toBitVec.toNat),
  ∀ (hsr :
      RdOK (s.regs.rsp.toBitVec - 104#64) (104 + 8)),
  ∀ (hsw :
      WrOK (s.regs.rsp.toBitVec - 104#64) (104 + 8)),
  ∀ (hr104 :
      (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104),
  ∀ (harea' :
      StackArea x.lo (s.regs.rsp.toBitVec - 104#64 - 8#64)),
  ∀ (hal' :
      (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0),
  ∀ (hlo8 :
      x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat),
  ∀ (hsA :
      StoreAcc2 x.B x.S x.x.img),
  ∀ (hB :
      RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length)),
  ∀ (hspb :
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec),
  ∀ (hbxr :
      s.regs.rbx = t.regs.rbx),
  ∀ (hbpr :
      s.regs.rbp = t.regs.rbp),
  ∀ (h12r :
      s.regs.r12 = t.regs.r12),
  ∀ (h13r :
      s.regs.r13 = t.regs.r13),
  ∀ (h14r :
      s.regs.r14 = t.regs.r14),
  ∀ (h15r :
      s.regs.r15 = t.regs.r15),
  ∀ (h14t :
      t.regs.r14.toBitVec = x.S),
  ∀ (h15t :
      t.regs.r15.toBitVec = x.B),
  ∀ (hget :
      x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat),
  ∀ (hareat :
      StackArea x.lo t.regs.rsp.toBitVec),
  ∀ (hφ64 :
      x.φ < 2 ^ 64),
  ∀ (s1 :
      MachineData),
  ∀ (na :
      Nat),
  ∀ (hh1 :
      Nat),
  ∀ (hn1 :
      Red.numArgsS x.σ.store x.a.a 0 = some na),
  ∀ (hfn1 :
      Red.appFnS x.σ.store x.a.a = some hh1),
  ∀ (hrax1 :
      (afterCall
                  {
                    regs :=
                      { rax := s.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s.regs.rcx, rdx := s.regs.rdx,
                        rsi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                        rdi := s.regs.rdi, rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s.regs.r8, r9 := s.regs.r9,
                        r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
                    zmms := s.zmms, status := Flags.sub (s.regs.rsp.toBitVec - 32#64) 72#64, df := s.df, dmem := s.dmem }
                  s1).regs.rax.toBitVec.toNat =
        na),
  ∀ (hrdx1 :
      (afterCall
                  {
                    regs :=
                      { rax := s.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s.regs.rcx, rdx := s.regs.rdx,
                        rsi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                        rdi := s.regs.rdi, rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s.regs.r8, r9 := s.regs.r9,
                        r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
                    zmms := s.zmms, status := Flags.sub (s.regs.rsp.toBitVec - 32#64) 72#64, df := s.df, dmem := s.dmem }
                  s1).regs.rdx.toBitVec.toNat =
        hh1),
  ∀ (hhv1 :
      (x.σ.store.viewE? hh1).isSome = true),
  ∀ (hp1 :
      2 ≤ hh1),
  ∀ (hw2 :
      hh1 + 3 ≤ x.x.img.us.length),
  ∀ (hh32 :
      hh1 < 2 ^ 32),
  ∀ (hax1' :
      s1.regs.rax.toBitVec.toNat = na),
  ∀ (hdx1' :
      s1.regs.rdx.toBitVec.toNat = hh1),
  ∀ (hhl :
      hh1 < x.x.img.us.length),
  ∀ (c :
      Handle),
  ∀ (us :
      Handle),
  ∀ (hv1 :
      x.σ.store.viewE? hh1 = some (NodeE.const c us)),
  ∀ (htag1 :
      Store.fld (hdrAt x.x.img.us hh1) 0 8 = tagOf (Node.e (NodeE.const c us))),
  ∀ (hfl1 :
      FieldsOK2 x.x.img.us hh1 (Node.e (NodeE.const c us))),
  ∀ (htv1 :
      BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD hh1 0#32)) =
        BitVec.ofNat 32 (tagOf (Node.e (NodeE.const c us)))),
  ∀ (hb :
      BitVec.ofNat 32 (tagOf (Node.e (NodeE.const c us))) = 4#32),
  ∀ (vc :
      NodeN),
  ∀ (hvc :
      x.σ.store.node? c = some (Node.n vc)),
  ∀ (hc32 :
      c < 2 ^ 32),
  ∀ (hpk :
      u64At x.x.img.us (hh1 + 2) = pack c us),
  ∀ (hrc :
      (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = c),
  ∀ (s2 :
      MachineData),
  ∀ (φ2 :
      Nat),
  ∀ (hφ2 :
      φ2 ≤ x.φ),
  ∀ (r_entry_g2_i1 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.rdi =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.rdi),
  ∀ (r_entry_g2_i2 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.r9 =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.r9),
  ∀ (r_entry_g2_i3 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.r10 =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.r10),
  ∀ (r_entry_g2_i4 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.r11 =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.r11),
  ∀ (hER :
      Env.EnvRep x.σ.store x.fe x.x.img x.x.env),
  ∀ (base :
      BitVec 64),
  ∀ (ws :
      List (BitVec 64)),
  ∀ (lim :
      Nat),
  ∀ (o :
      Nat),
  ∀ (Oth :
      SepProp),
  ∀ (hraxN :
      (afterCall
                  {
                    regs :=
                      { rax := s1.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx :=
                          {
                            toBitVec :=
                              BitVec.setWidth 64
                                (BitVec.setWidth 32
                                  (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                        rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                        rdi :=
                          { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                        rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                        r10 := s1.regs.r10, r11 := s1.regs.r11,
                        r12 :=
                          { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                        r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                    zmms := s1.zmms,
                    status :=
                      Flags.sub
                        (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) 4#32,
                    dmem := s1.dmem }
                  s2).regs.rax.toBitVec.toNat =
        base.toNat + 8 * o),
  ∀ (hdxN :
      (afterCall
                {
                  regs :=
                    { rax := s1.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                      rdi := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                      r10 := s1.regs.r10, r11 := s1.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s1.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s1.dmem }
                s2).regs.rdx.toBitVec =
        base),
  ∀ (hlim' :
      lim ≤ ws.length),
  ∀ (hbg :
      base.toNat + 8 * ws.length ≤ 2 ^ 64),
  ∀ (hb0 :
      0 < base.toNat),
  ∀ (hOr :
      base = x.x.env.eb ∧ ws = x.x.env.ews ∧ lim = x.x.env.et ∨ base = x.x.env.rb ∧ ws = x.x.env.rws ∧ lim = x.x.env.rt),
  ∀ (hEC :
      EnvCells s.regs.r14.toBitVec x.x.env = base ↦₆₄* ws ∗ Oth),
  ∀ (hEA :
      EnvAcc x.x.env),
  ∀ (hraxN' :
      s2.regs.rax.toBitVec.toNat = base.toNat + 8 * o),
  ∀ (hrb :
      RdOK base (8 * ws.length)),
  ∀ (ho6 :
      o + 6 ≤ lim),
  ∀ (hEnv :
      W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env = base ↦₆₄* ws ∗ Oth),
  ∀ (i0 :
      (s2.regs.rax.toBitVec - base).toNat / 8 = o),
  ∀ (i12 :
      (s2.regs.rax.toBitVec + 12#64 - base).toNat / 8 = o + 1),
  ∀ (m12 :
      (s2.regs.rax.toBitVec + 12#64 - base).toNat % 8 = 4),
  ∀ (i24 :
      (s2.regs.rax.toBitVec + 24#64 - base).toNat / 8 = o + 3),
  ∀ (i28 :
      (s2.regs.rax.toBitVec + 28#64 - base).toNat / 8 = o + 3),
  ∀ (m28 :
      (s2.regs.rax.toBitVec + 28#64 - base).toNat % 8 = 4),
  ∀ (r_entry_g2_i5 :
      Bool),
  ∀ (r_entry_g2_i6 :
      (s2.regs.rax.toBitVec == 0#64) = false),
  ∀ (hb5 :
      BitVec.setWidth 8 (ws.getD o 0#64) = 5#8),
  ∀ (heq :
      s1.regs.rax.toBitVec =
        BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64 >>> (8 * 4))) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64))),
  ∀ (cvF2 :
      CValH),
  ∀ (np :
      Nat),
  ∀ (nf :
      Nat),
  ∀ (T0 :
      Handle),
  ∀ (hfv :
      EnvV.findV x.σ.store x.fe c = some (CInfoH.ctorInfo cvF2 np nf T0)),
  ∀ (hfa2 :
      CRecAt x.x.env (CInfoH.ctorInfo cvF2 np nf T0)
        (afterCall
                {
                  regs :=
                    { rax := s1.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                      rdi := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                      r10 := s1.regs.r10, r11 := s1.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s1.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s1.dmem }
                s2).regs.rax.toBitVec
        (afterCall
                {
                  regs :=
                    { rax := s1.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                      rdi := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                      r10 := s1.regs.r10, r11 := s1.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s1.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s1.dmem }
                s2).regs.rdx.toBitVec),
  ∀ (hcr :
      CRecOK ws lim o (CInfoH.ctorInfo cvF2 np nf T0)),
  ∀ (hnp :
      Store.fld (ws.getD (o + 3) 0) 0 32 = np),
  ∀ (hnf :
      Store.fld (ws.getD (o + 3) 0) 32 32 = nf),
  ∀ (hT :
      Store.fld (ws.getD (o + 2) 0) 32 32 = T0),
  ∀ (hna' :
      na = np + nf),
  ∀ (aargs :
      List Handle),
  ∀ (haa :
      Red.appArgsAccS x.σ.store x.a.a [] = some aargs),
  ∀ (s3 :
      MachineData),
  ∀ (tb :
      Handle),
  ∀ (σ3 :
      RState),
  ∀ (x3 :
      KImg W.withEnv),
  ∀ (φ3 :
      Nat),
  ∀ (hrep3 :
      KRep W.withEnv (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).fe x3 σ3),
  ∀ (hgeo3 :
      KGeom W.withEnv (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).x x3),
  ∀ (hext3 :
      (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).σ.store.Ext σ3.store),
  ∀ (hφ3 :
      φ3 ≤ (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).φ),
  ∀ (hext3_pk :
      ConLecheX86.F2.Prove.F7.KPadsKept (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).σ.store σ3.store (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).x.img x3.img),
  ∀ (hrax3 :
      (afterCall
                    {
                      regs :=
                        { rax := s2.regs.rax,
                          rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                          rcx :=
                            {
                              toBitVec :=
                                BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) },
                          rdx := s.regs.rdx, rsi := { toBitVec := 1#64 },
                          rdi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                          rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                          rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s2.regs.r8, r9 := s2.regs.r9,
                          r10 := s2.regs.r10, r11 := s2.regs.r11,
                          r12 :=
                            { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                          r13 :=
                            {
                              toBitVec :=
                                s2.regs.rdx.toBitVec +
                                  BitVec.setWidth 64
                                      (BitVec.setWidth 32
                                        (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                          (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                    8#64 },
                          r14 := s.regs.r14, r15 := s.regs.r15 },
                      zmms := s2.zmms,
                      status :=
                        Flags.sub s1.regs.rax.toBitVec
                          (BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (ws.getD ((s2.regs.rax.toBitVec + 28#64 - base).toNat / 8) 0#64 >>>
                                  (8 * ((s2.regs.rax.toBitVec + 28#64 - base).toNat % 8)))) +
                            BitVec.setWidth 64
                              (BitVec.setWidth 32 (ws.getD ((s2.regs.rax.toBitVec + 24#64 - base).toNat / 8) 0#64))),
                      dmem := s2.dmem }
                    s3).noMem.regs.rax.toBitVec.toNat =
        tb),
  ∀ (hltb :
      LiveE σ3.store tb),
  ∀ (hmi :
      (K x.fe n x.e).inferIO x.a.d x.a.b x.σ = Except.ok (tb, σ3)),
  ∀ (htb32 :
      tb < 2 ^ 32),
  ∀ (henv3 :
      x3.env = x.x.env),
  ∀ (s' : MachineData) (v : Handle) (σ' : RState) (x' : KImg W.withEnv) (φ' : Nat),
    (K (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).fe n
              (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).e).whnf
          (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).a.d
          (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).a.i
          (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).σ =
        Except.ok (v, σ') →
      (KSig.mk HD.regs resH (fun x => emp) (fun x => True) 0).res v σ'
          (afterCall
              (MachineData.mk
                (Reg64s.mk s3.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  s3.regs.rcx s3.regs.rdx s.regs.rdx
                  (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s3.regs.r8 s3.regs.r9 s3.regs.r10 s3.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  (UInt64.ofBitVec
                    (s2.regs.rdx.toBitVec +
                      BitVec.setWidth 64
                          (BitVec.setWidth 32
                            (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                              (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                        8#64))
                  s.regs.r14 s.regs.r15)
                s3.zmms s3.status false s3.dmem)
              s').noMem →
        KRep W.withEnv (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).fe x' σ' →
          KGeom W.withEnv (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).x x' →
            (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).σ.store.Ext σ'.store →
              φ' ≤ (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).φ →
                ConLecheX86.F2.Prove.F7.KPadsKept (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).σ.store σ'.store
                  (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).x.img x'.img →
                wpS
                  (⸨prog|
                    movl %eax, %edi
                    movq %rdi, 56(%rbp)
                    call spine_len
                    movzbl (%r15, %rdx, 4), %ecx
                    cmpl $4, %ecx
                    jnz struct_eta_full__false
                    movq %rax, 40(%rbp)
                    movl 12(%r15, %rdx, 4), %esi
                    movq %rsi, 64(%rbp)
                    movl 8(%r15, %rdx, 4), %edi
                    movq %rdi, 32(%rbp)
                    call env_find_table
                    testq %rax, %rax
                    jz struct_eta_full__false
                    testl $65536, (%rdx)
                    jz struct_eta_full__false
                    movl (%rax), %esi
                    cmpq 24(%rbp), %rsi
                    jnz struct_eta_full__false
                    movl 8(%rax), %esi
                    cmpq 40(%rbp), %rsi
                    jnz struct_eta_full__false
                    movl 4(%rax), %esi
                    movq %rsi, 48(%rbp)
                    movl 12(%rdx), %esi
                    lea (%rcx, %rsi, 8), %rsi
                    movl (%rsi), %ecx
                    movq 64(%rbp), %rdi
                    cmpq 8(%r15, %rdi, 4), %rcx
                    jnz struct_eta_full__false
                    cmpl (%r13), %ecx
                    jnz struct_eta_full__false⸩)
                  (fun s' =>
                    Runs (Host.addrOf (k + List.length b0)) s'
                      ((cuts W K n x R ra t).Tgt ((structEtaFullC W.withEnv K n).Outcome 0 x R ra t) (2 ^ 64)))
                  (fun a s' =>
                    Runs a s' ((cuts W K n x R ra t).Tgt ((structEtaFullC W.withEnv K n).Outcome 0 x R ra t) (2 ^ 64)))
                  (afterCall
                    (MachineData.mk
                      (Reg64s.mk s3.regs.rax
                        (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec))) s3.regs.rcx
                        s3.regs.rdx s.regs.rdx
                        (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)))
                        (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                        (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) s3.regs.r8 s3.regs.r9 s3.regs.r10 s3.regs.r11
                        (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                        (UInt64.ofBitVec
                          (s2.regs.rdx.toBitVec +
                            BitVec.setWidth 64
                                (BitVec.setWidth 32
                                  (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                    (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                              8#64))
                        s.regs.r14 s.regs.r15)
                      s3.zmms s3.status false s3.dmem)
                    s')
                  (KAt W.withEnv (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)) x' φ'
                      ((KSig.mk HD.regs resH (fun x => emp) (fun x => True) 0).xcells
                        (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).a)
                      (MachineData.mk
                              (Reg64s.mk s3.regs.rax
                                (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                                s3.regs.rcx s3.regs.rdx s.regs.rdx
                                (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)))
                                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) s3.regs.r8 s3.regs.r9 s3.regs.r10
                                s3.regs.r11
                                (UInt64.ofBitVec
                                  (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                                (UInt64.ofBitVec
                                  (s2.regs.rdx.toBitVec +
                                    BitVec.setWidth 64
                                        (BitVec.setWidth 32
                                          (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                            (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                      8#64))
                                s.regs.r14 s.regs.r15)
                              s3.zmms s3.status false s3.dmem).regs.rsp.toBitVec
                      ((s.regs.rsp.toBitVec - 80#64) ↦₆₄
                          BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) ∗
                        (s.regs.rsp.toBitVec - 88#64) ↦₆₄ s1.regs.rax.toBitVec ∗
                          (s.regs.rsp.toBitVec - 96#64) ↦₆₄ s.regs.rdx.toBitVec ∗
                            (s.regs.rsp.toBitVec - 104#64) ↦₆₄
                                BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) ∗
                              (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
                                (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
                                  (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
                                    (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
                                      s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                                        (memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
                                            memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
                                              memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
                                                memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗
                                                  memRegion (s.regs.rsp.toBitVec - 72#64) 8) ∗
                                          R)).Satisfies

set_option linter.unusedVariables false in
/-- The goal of `r_entry_pf` after the table gates passed (`rename_i hzeta hce hpe`), with every hypothesis of that point bound in order. -/
def r_entry_G3 : Prop :=
  ∀ [r_entry_g3_i0 :
      XHost],
  ∀ (W :
      KView),
  ∀ (K :
      EnvV → Nat → Bool → KnotH),
  ∀ {k :
      Nat},
  ∀ (hk :
      XInfixAt code k),
  ∀ (n :
      Nat),
  ∀ (hK :
      KnotMeets W.withEnv K n),
  ∀ (hSL :
      F5.Spine.spineLenC2.Meets 0 (Kraken.label! "spine_len")),
  ∀ (hEF :
      Env.envFindC.Meets 0 (Kraken.label! "env_find")),
  ∀ (hET :
      Env.envFindTableC.Meets 0 (Kraken.label! "env_find_table")),
  ∀ (x :
      KArgs W.withEnv HHD),
  ∀ (R :
      SepProp),
  ∀ (ra :
      Int64),
  ∀ (t :
      MachineData),
  ∀ (s :
      MachineData),
  ∀ (m :
      DataMem),
  ∀ (hmem :
      m ⊨
        s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (KCells W.withEnv x.S x.B x.x ∗
              KnotWords x.S x.lim x.φ x.e ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
            R),
  ∀ (hsp :
      s.regs.rsp = t.regs.rsp),
  ∀ (hsaved :
      Kraken.X64.SysV.SavedRegs t s),
  ∀ (hdf :
      s.df = false),
  ∀ (hkept :
      Kept t s),
  ∀ (hal :
      s.regs.rsp.toBitVec.toNat % 16 = 8),
  ∀ (h14 :
      s.regs.r14.toBitVec = x.S),
  ∀ (h15 :
      s.regs.r15.toBitVec = x.B),
  ∀ (hdi :
      s.regs.rdi.toBitVec.toNat = x.a.a),
  ∀ (hsi :
      s.regs.rsi.toBitVec.toNat = x.a.b),
  ∀ (hdx :
      s.regs.rdx.toBitVec.toNat = x.a.d),
  ∀ (hla :
      LiveE x.σ.store x.a.a),
  ∀ (hlb :
      LiveE x.σ.store x.a.b),
  ∀ (hrep :
      KRep W.withEnv x.fe x.x x.σ),
  ∀ (hφn :
      x.φ ≤ n),
  ∀ (hφt :
      x.φ ≤ fuelTop),
  ∀ (hlim :
      x.lo.toNat + cStackSlack ≤ x.lim.toNat),
  ∀ (hacc :
      KAcc W.withEnv x.S x.B x.x),
  ∀ (harea :
      StackArea x.lo s.regs.rsp.toBitVec),
  ∀ (ha32 :
      x.a.a < 2 ^ 32),
  ∀ (hb32 :
      x.a.b < 2 ^ 32),
  ∀ (hcs :
      cStackSlack = 1048576),
  ∀ (hSw :
      WrOK s.regs.r14.toBitVec 4096),
  ∀ (hg :
      s.regs.rsp.toBitVec.ult x.lim = false),
  ∀ (hge :
      x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat),
  ∀ (h104 :
      x.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat),
  ∀ (h112 :
      x.lo.toNat + 112 ≤ s.regs.rsp.toBitVec.toNat),
  ∀ (hsr :
      RdOK (s.regs.rsp.toBitVec - 104#64) (104 + 8)),
  ∀ (hsw :
      WrOK (s.regs.rsp.toBitVec - 104#64) (104 + 8)),
  ∀ (hr104 :
      (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104),
  ∀ (harea' :
      StackArea x.lo (s.regs.rsp.toBitVec - 104#64 - 8#64)),
  ∀ (hal' :
      (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0),
  ∀ (hlo8 :
      x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat),
  ∀ (hsA :
      StoreAcc2 x.B x.S x.x.img),
  ∀ (hB :
      RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length)),
  ∀ (hspb :
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec),
  ∀ (hbxr :
      s.regs.rbx = t.regs.rbx),
  ∀ (hbpr :
      s.regs.rbp = t.regs.rbp),
  ∀ (h12r :
      s.regs.r12 = t.regs.r12),
  ∀ (h13r :
      s.regs.r13 = t.regs.r13),
  ∀ (h14r :
      s.regs.r14 = t.regs.r14),
  ∀ (h15r :
      s.regs.r15 = t.regs.r15),
  ∀ (h14t :
      t.regs.r14.toBitVec = x.S),
  ∀ (h15t :
      t.regs.r15.toBitVec = x.B),
  ∀ (hget :
      x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat),
  ∀ (hareat :
      StackArea x.lo t.regs.rsp.toBitVec),
  ∀ (hφ64 :
      x.φ < 2 ^ 64),
  ∀ (s1 :
      MachineData),
  ∀ (na :
      Nat),
  ∀ (hh1 :
      Nat),
  ∀ (hn1 :
      Red.numArgsS x.σ.store x.a.a 0 = some na),
  ∀ (hfn1 :
      Red.appFnS x.σ.store x.a.a = some hh1),
  ∀ (hrax1 :
      (afterCall
                  {
                    regs :=
                      { rax := s.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s.regs.rcx, rdx := s.regs.rdx,
                        rsi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                        rdi := s.regs.rdi, rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s.regs.r8, r9 := s.regs.r9,
                        r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
                    zmms := s.zmms, status := Flags.sub (s.regs.rsp.toBitVec - 32#64) 72#64, df := s.df, dmem := s.dmem }
                  s1).regs.rax.toBitVec.toNat =
        na),
  ∀ (hrdx1 :
      (afterCall
                  {
                    regs :=
                      { rax := s.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s.regs.rcx, rdx := s.regs.rdx,
                        rsi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                        rdi := s.regs.rdi, rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s.regs.r8, r9 := s.regs.r9,
                        r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
                    zmms := s.zmms, status := Flags.sub (s.regs.rsp.toBitVec - 32#64) 72#64, df := s.df, dmem := s.dmem }
                  s1).regs.rdx.toBitVec.toNat =
        hh1),
  ∀ (hhv1 :
      (x.σ.store.viewE? hh1).isSome = true),
  ∀ (hp1 :
      2 ≤ hh1),
  ∀ (hw2 :
      hh1 + 3 ≤ x.x.img.us.length),
  ∀ (hh32 :
      hh1 < 2 ^ 32),
  ∀ (hax1' :
      s1.regs.rax.toBitVec.toNat = na),
  ∀ (hdx1' :
      s1.regs.rdx.toBitVec.toNat = hh1),
  ∀ (hhl :
      hh1 < x.x.img.us.length),
  ∀ (c :
      Handle),
  ∀ (us :
      Handle),
  ∀ (hv1 :
      x.σ.store.viewE? hh1 = some (NodeE.const c us)),
  ∀ (htag1 :
      Store.fld (hdrAt x.x.img.us hh1) 0 8 = tagOf (Node.e (NodeE.const c us))),
  ∀ (hfl1 :
      FieldsOK2 x.x.img.us hh1 (Node.e (NodeE.const c us))),
  ∀ (htv1 :
      BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD hh1 0#32)) =
        BitVec.ofNat 32 (tagOf (Node.e (NodeE.const c us)))),
  ∀ (hb :
      BitVec.ofNat 32 (tagOf (Node.e (NodeE.const c us))) = 4#32),
  ∀ (vc :
      NodeN),
  ∀ (hvc :
      x.σ.store.node? c = some (Node.n vc)),
  ∀ (hc32 :
      c < 2 ^ 32),
  ∀ (hpk :
      u64At x.x.img.us (hh1 + 2) = pack c us),
  ∀ (hrc :
      (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = c),
  ∀ (s2 :
      MachineData),
  ∀ (φ2 :
      Nat),
  ∀ (hφ2 :
      φ2 ≤ x.φ),
  ∀ (r_entry_g3_i1 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.rdi =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.rdi),
  ∀ (r_entry_g3_i2 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.r9 =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.r9),
  ∀ (r_entry_g3_i3 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.r10 =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.r10),
  ∀ (r_entry_g3_i4 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.r11 =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.r11),
  ∀ (hER :
      Env.EnvRep x.σ.store x.fe x.x.img x.x.env),
  ∀ (base :
      BitVec 64),
  ∀ (ws :
      List (BitVec 64)),
  ∀ (lim :
      Nat),
  ∀ (o :
      Nat),
  ∀ (Oth :
      SepProp),
  ∀ (hraxN :
      (afterCall
                  {
                    regs :=
                      { rax := s1.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx :=
                          {
                            toBitVec :=
                              BitVec.setWidth 64
                                (BitVec.setWidth 32
                                  (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                        rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                        rdi :=
                          { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                        rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                        r10 := s1.regs.r10, r11 := s1.regs.r11,
                        r12 :=
                          { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                        r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                    zmms := s1.zmms,
                    status :=
                      Flags.sub
                        (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) 4#32,
                    dmem := s1.dmem }
                  s2).regs.rax.toBitVec.toNat =
        base.toNat + 8 * o),
  ∀ (hdxN :
      (afterCall
                {
                  regs :=
                    { rax := s1.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                      rdi := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                      r10 := s1.regs.r10, r11 := s1.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s1.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s1.dmem }
                s2).regs.rdx.toBitVec =
        base),
  ∀ (hlim' :
      lim ≤ ws.length),
  ∀ (hbg :
      base.toNat + 8 * ws.length ≤ 2 ^ 64),
  ∀ (hb0 :
      0 < base.toNat),
  ∀ (hOr :
      base = x.x.env.eb ∧ ws = x.x.env.ews ∧ lim = x.x.env.et ∨ base = x.x.env.rb ∧ ws = x.x.env.rws ∧ lim = x.x.env.rt),
  ∀ (hEC :
      EnvCells s.regs.r14.toBitVec x.x.env = base ↦₆₄* ws ∗ Oth),
  ∀ (hEA_r_entry_g3_s5 :
      EnvAcc x.x.env),
  ∀ (hraxN' :
      s2.regs.rax.toBitVec.toNat = base.toNat + 8 * o),
  ∀ (hrb :
      RdOK base (8 * ws.length)),
  ∀ (ho6 :
      o + 6 ≤ lim),
  ∀ (hEnv :
      W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env = base ↦₆₄* ws ∗ Oth),
  ∀ (i0 :
      (s2.regs.rax.toBitVec - base).toNat / 8 = o),
  ∀ (i12 :
      (s2.regs.rax.toBitVec + 12#64 - base).toNat / 8 = o + 1),
  ∀ (m12 :
      (s2.regs.rax.toBitVec + 12#64 - base).toNat % 8 = 4),
  ∀ (i24 :
      (s2.regs.rax.toBitVec + 24#64 - base).toNat / 8 = o + 3),
  ∀ (i28 :
      (s2.regs.rax.toBitVec + 28#64 - base).toNat / 8 = o + 3),
  ∀ (m28 :
      (s2.regs.rax.toBitVec + 28#64 - base).toNat % 8 = 4),
  ∀ (r_entry_g3_i6 :
      Bool),
  ∀ (r_entry_g3_i7 :
      (s2.regs.rax.toBitVec == 0#64) = false),
  ∀ (hb5 :
      BitVec.setWidth 8 (ws.getD o 0#64) = 5#8),
  ∀ (heq :
      s1.regs.rax.toBitVec =
        BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64 >>> (8 * 4))) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64))),
  ∀ (cvF2 :
      CValH),
  ∀ (np :
      Nat),
  ∀ (nf :
      Nat),
  ∀ (T0 :
      Handle),
  ∀ (hfv :
      EnvV.findV x.σ.store x.fe c = some (CInfoH.ctorInfo cvF2 np nf T0)),
  ∀ (hfa2 :
      CRecAt x.x.env (CInfoH.ctorInfo cvF2 np nf T0)
        (afterCall
                {
                  regs :=
                    { rax := s1.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                      rdi := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                      r10 := s1.regs.r10, r11 := s1.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s1.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s1.dmem }
                s2).regs.rax.toBitVec
        (afterCall
                {
                  regs :=
                    { rax := s1.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                      rdi := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                      r10 := s1.regs.r10, r11 := s1.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s1.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s1.dmem }
                s2).regs.rdx.toBitVec),
  ∀ (hcr :
      CRecOK ws lim o (CInfoH.ctorInfo cvF2 np nf T0)),
  ∀ (hnp :
      Store.fld (ws.getD (o + 3) 0) 0 32 = np),
  ∀ (hnf :
      Store.fld (ws.getD (o + 3) 0) 32 32 = nf),
  ∀ (hT :
      Store.fld (ws.getD (o + 2) 0) 32 32 = T0),
  ∀ (hna' :
      na = np + nf),
  ∀ (aargs :
      List Handle),
  ∀ (haa :
      Red.appArgsAccS x.σ.store x.a.a [] = some aargs),
  ∀ (s3 :
      MachineData),
  ∀ (tb :
      Handle),
  ∀ (σ3 :
      RState),
  ∀ (x3 :
      KImg W.withEnv),
  ∀ (φ3 :
      Nat),
  ∀ (hrep3 :
      KRep W.withEnv (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).fe x3 σ3),
  ∀ (hgeo3 :
      KGeom W.withEnv (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).x x3),
  ∀ (hext3 :
      (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).σ.store.Ext σ3.store),
  ∀ (hφ3 :
      φ3 ≤ (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).φ),
  ∀ (hext3_pk :
      ConLecheX86.F2.Prove.F7.KPadsKept (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).σ.store σ3.store (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).x.img x3.img),
  ∀ (hrax3 :
      (afterCall
                    {
                      regs :=
                        { rax := s2.regs.rax,
                          rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                          rcx :=
                            {
                              toBitVec :=
                                BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) },
                          rdx := s.regs.rdx, rsi := { toBitVec := 1#64 },
                          rdi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                          rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                          rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s2.regs.r8, r9 := s2.regs.r9,
                          r10 := s2.regs.r10, r11 := s2.regs.r11,
                          r12 :=
                            { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                          r13 :=
                            {
                              toBitVec :=
                                s2.regs.rdx.toBitVec +
                                  BitVec.setWidth 64
                                      (BitVec.setWidth 32
                                        (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                          (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                    8#64 },
                          r14 := s.regs.r14, r15 := s.regs.r15 },
                      zmms := s2.zmms,
                      status :=
                        Flags.sub s1.regs.rax.toBitVec
                          (BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (ws.getD ((s2.regs.rax.toBitVec + 28#64 - base).toNat / 8) 0#64 >>>
                                  (8 * ((s2.regs.rax.toBitVec + 28#64 - base).toNat % 8)))) +
                            BitVec.setWidth 64
                              (BitVec.setWidth 32 (ws.getD ((s2.regs.rax.toBitVec + 24#64 - base).toNat / 8) 0#64))),
                      dmem := s2.dmem }
                    s3).noMem.regs.rax.toBitVec.toNat =
        tb),
  ∀ (hltb :
      LiveE σ3.store tb),
  ∀ (hmi :
      (K x.fe n x.e).inferIO x.a.d x.a.b x.σ = Except.ok (tb, σ3)),
  ∀ (htb32 :
      tb < 2 ^ 32),
  ∀ (henv3 :
      x3.env = x.x.env),
  ∀ (s4 :
      MachineData),
  ∀ (wtb :
      Handle),
  ∀ (σ4 :
      RState),
  ∀ (x4 :
      KImg W.withEnv),
  ∀ (φ4 :
      Nat),
  ∀ (hmw :
      (K (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).fe n
              (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).e).whnf
          (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).a.d
          (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).a.i
          (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).σ =
        Except.ok (wtb, σ4)),
  ∀ (hrep4 :
      KRep W.withEnv (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).fe x4 σ4),
  ∀ (hgeo4 :
      KGeom W.withEnv (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).x x4),
  ∀ (hext4 :
      (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).σ.store.Ext σ4.store),
  ∀ (hφ4 :
      φ4 ≤ (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).φ),
  ∀ (hext4_pk :
      ConLecheX86.F2.Prove.F7.KPadsKept (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).σ.store σ4.store (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).x.img x4.img),
  ∀ (hrax4 :
      (afterCall
                    {
                      regs :=
                        { rax := s3.regs.rax,
                          rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                          rcx := s3.regs.rcx, rdx := s3.regs.rdx, rsi := s.regs.rdx,
                          rdi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec) },
                          rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                          rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s3.regs.r8, r9 := s3.regs.r9,
                          r10 := s3.regs.r10, r11 := s3.regs.r11,
                          r12 :=
                            { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                          r13 :=
                            {
                              toBitVec :=
                                s2.regs.rdx.toBitVec +
                                  BitVec.setWidth 64
                                      (BitVec.setWidth 32
                                        (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                          (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                    8#64 },
                          r14 := s.regs.r14, r15 := s.regs.r15 },
                      zmms := s3.zmms, status := s3.status, dmem := s3.dmem }
                    s4).noMem.regs.rax.toBitVec.toNat =
        wtb),
  ∀ (hlwtb :
      LiveE σ4.store wtb),
  ∀ (hwtb32 :
      wtb < 2 ^ 32),
  ∀ (henv4 :
      x4.env = x.x.env),
  ∀ (hacc4 :
      KAcc W.withEnv x.S x.B x4),
  ∀ (hsA4 :
      StoreAcc2 x.B x.S x4.img),
  ∀ (hB4 :
      RdOK s.regs.r15.toBitVec (4 * x4.img.us.length)),
  ∀ (hEA4 :
      EnvAcc x4.env),
  ∀ (hre4 :
      RdOK x4.env.eb (8 * x4.env.ews.length)),
  ∀ (hgeo34 :
      KGeom W.withEnv x.x x4),
  ∀ (hext34 :
      x.σ.store.Ext σ4.store),
  ∀ (hφ42 :
      φ4 ≤ x.φ),
  ∀ (hext34_pk :
      ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ4.store x.x.img x4.img),
  ∀ (hfs :
      EnvV.findV σ4.store x.fe c = EnvV.findV x.σ.store x.fe c),
  ∀ (hgo :
      structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
        StructEtaFull.W x.e (K x.fe n x.e) x.fe x.a.d x.a.b c cvF2 us aargs wtb σ4),
  ∀ (s5 :
      MachineData),
  ∀ (kt :
      Nat),
  ∀ (hw5 :
      Nat),
  ∀ (hn5 :
      Red.numArgsS σ4.store wtb 0 = some kt),
  ∀ (hfn5 :
      Red.appFnS σ4.store wtb = some hw5),
  ∀ (hrax5 :
      (afterCall
                  {
                    regs :=
                      { rax := s4.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s4.regs.rcx, rdx := s4.regs.rdx, rsi := s4.regs.rsi,
                        rdi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec) },
                        rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s4.regs.r8, r9 := s4.regs.r9,
                        r10 := s4.regs.r10, r11 := s4.regs.r11,
                        r12 :=
                          { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                        r13 :=
                          {
                            toBitVec :=
                              s2.regs.rdx.toBitVec +
                                BitVec.setWidth 64
                                    (BitVec.setWidth 32
                                      (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                        (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                  8#64 },
                        r14 := s.regs.r14, r15 := s.regs.r15 },
                    zmms := s4.zmms, status := s4.status, dmem := s4.dmem }
                  s5).regs.rax.toBitVec.toNat =
        kt),
  ∀ (hrdx5 :
      (afterCall
                  {
                    regs :=
                      { rax := s4.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s4.regs.rcx, rdx := s4.regs.rdx, rsi := s4.regs.rsi,
                        rdi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec) },
                        rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s4.regs.r8, r9 := s4.regs.r9,
                        r10 := s4.regs.r10, r11 := s4.regs.r11,
                        r12 :=
                          { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                        r13 :=
                          {
                            toBitVec :=
                              s2.regs.rdx.toBitVec +
                                BitVec.setWidth 64
                                    (BitVec.setWidth 32
                                      (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                        (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                  8#64 },
                        r14 := s.regs.r14, r15 := s.regs.r15 },
                    zmms := s4.zmms, status := s4.status, dmem := s4.dmem }
                  s5).regs.rdx.toBitVec.toNat =
        hw5),
  ∀ (hhv5 :
      (σ4.store.viewE? hw5).isSome = true),
  ∀ (hpw :
      2 ≤ hw5),
  ∀ (hw2w :
      hw5 + 3 ≤ x4.img.us.length),
  ∀ (hhw32 :
      hw5 < 2 ^ 32),
  ∀ (hax5' :
      s5.regs.rax.toBitVec.toNat = kt),
  ∀ (hdx5' :
      s5.regs.rdx.toBitVec.toNat = hw5),
  ∀ (hhlw :
      hw5 < x4.img.us.length),
  ∀ (T :
      Handle),
  ∀ (us' :
      Handle),
  ∀ (hvw :
      σ4.store.viewE? hw5 = some (NodeE.const T us')),
  ∀ (htagw :
      Store.fld (hdrAt x4.img.us hw5) 0 8 = tagOf (Node.e (NodeE.const T us'))),
  ∀ (hflw :
      FieldsOK2 x4.img.us hw5 (Node.e (NodeE.const T us'))),
  ∀ (htvw :
      BitVec.setWidth 32 (BitVec.setWidth 8 (x4.img.us.getD hw5 0#32)) =
        BitVec.ofNat 32 (tagOf (Node.e (NodeE.const T us')))),
  ∀ (hbw :
      BitVec.ofNat 32 (tagOf (Node.e (NodeE.const T us'))) = 4#32),
  ∀ (vT :
      NodeN),
  ∀ (hvT :
      σ4.store.node? T = some (Node.n vT)),
  ∀ (hT32 :
      T < 2 ^ 32),
  ∀ (hpkw :
      u64At x4.img.us (hw5 + 2) = pack T us'),
  ∀ (hrT :
      (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = T),
  ∀ (hEA :
      EnvAcc x.x.env),
  ∀ (hre :
      RdOK x.x.env.eb (8 * x.x.env.ews.length)),
  ∀ (hER4 :
      Env.EnvRep σ4.store x.fe x4.img x4.env),
  ∀ (s6 :
      MachineData),
  ∀ (tbl :
      ProjTableH),
  ∀ (hft :
      EnvV.findTableV σ4.store x.fe T = some tbl),
  ∀ (pT :
      Nat),
  ∀ (cT :
      CInfoH),
  ∀ (hrcx :
      (afterCall
                {
                  regs :=
                    { rax := s5.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s5.regs.rdx,
                      rsi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      rdi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s5.regs.r8, r9 := s5.regs.r9,
                      r10 := s5.regs.r10, r11 := s5.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 :=
                        {
                          toBitVec :=
                            s2.regs.rdx.toBitVec +
                              BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                8#64 },
                      r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s5.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s5.dmem }
                s6).regs.rcx.toBitVec =
        x4.env.eb),
  ∀ (hrax6 :
      (afterCall
                {
                  regs :=
                    { rax := s5.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s5.regs.rdx,
                      rsi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      rdi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s5.regs.r8, r9 := s5.regs.r9,
                      r10 := s5.regs.r10, r11 := s5.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 :=
                        {
                          toBitVec :=
                            s2.regs.rdx.toBitVec +
                              BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                8#64 },
                      r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s5.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s5.dmem }
                s6).regs.rax.toBitVec =
        x4.env.eb + BitVec.ofNat 64 (8 * pT)),
  ∀ (hnameT :
      cT.cv.name = tbl.structName),
  ∀ (hp0 :
      0 < pT),
  ∀ (hpt :
      pT + tableWords tbl.numFields ≤ x4.env.et),
  ∀ (htab :
      tableAt x4.env.ews pT cT = tbl),
  ∀ (oT' :
      Nat),
  ∀ (hrdx6' :
      (afterCall
                {
                  regs :=
                    { rax := s5.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s5.regs.rdx,
                      rsi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      rdi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s5.regs.r8, r9 := s5.regs.r9,
                      r10 := s5.regs.r10, r11 := s5.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 :=
                        {
                          toBitVec :=
                            s2.regs.rdx.toBitVec +
                              BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                8#64 },
                      r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s5.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s5.dmem }
                s6).regs.rdx.toBitVec =
        x4.env.eb + BitVec.ofNat 64 (8 * oT')),
  ∀ (heg :
      0 < x4.env.eb.toNat ∧ x4.env.eb.toNat + 8 * x4.env.ews.length ≤ 2 ^ 64),
  ∀ (hetl :
      x4.env.et ≤ x4.env.ews.length),
  ∀ (ho6T' :
      oT' + 6 ≤ x4.env.et),
  ∀ (hrdx6 :
      (afterCall
                {
                  regs :=
                    { rax := s5.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s5.regs.rdx,
                      rsi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      rdi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s5.regs.r8, r9 := s5.regs.r9,
                      r10 := s5.regs.r10, r11 := s5.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 :=
                        {
                          toBitVec :=
                            s2.regs.rdx.toBitVec +
                              BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                8#64 },
                      r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s5.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s5.dmem }
                s6).regs.rdx.toBitVec =
        x4.env.eb + BitVec.ofNat 64 (8 * oT')),
  ∀ (hcrT :
      CRecOK x4.env.ews x4.env.et oT' cT),
  ∀ (hkindT :
      kindOf x4.env.ews oT' = 4),
  ∀ (hc5 :
      c5Of x4.env.ews oT' = pT),
  ∀ (ho6T :
      oT' + 6 ≤ x4.env.et),
  ∀ (cvT :
      CValH),
  ∀ (capsF2 :
      IndCapsH),
  ∀ (hcrT' :
      CRecOK x4.env.ews x4.env.et oT' (CInfoH.indInfo cvT capsF2)),
  ∀ (hfT :
      EnvV.findV σ4.store x.fe T = some (CInfoH.indInfo cvT capsF2)),
  ∀ (hbit :
      BitIs (x4.env.ews.getD oT' 0) 16 capsF2.eta),
  ∀ (hrdxN :
      s6.regs.rdx.toBitVec.toNat = x4.env.eb.toNat + 8 * oT'),
  ∀ (htw :
      pT + 2 ≤ x4.env.et),
  ∀ (hraxN6 :
      s6.regs.rax.toBitVec.toNat = x4.env.eb.toNat + 8 * pT),
  ∀ (iD :
      (s6.regs.rdx.toBitVec - x4.env.eb).toNat / 8 = oT'),
  ∀ (iA :
      (s6.regs.rax.toBitVec - x4.env.eb).toNat / 8 = pT),
  ∀ (iA1 :
      (s6.regs.rax.toBitVec + 8#64 - x4.env.eb).toNat / 8 = pT + 1),
  ∀ (iA4 :
      (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat / 8 = pT),
  ∀ (mA4 :
      (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat % 8 = 4),
  ∀ (iD12 :
      (s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8 = oT' + 1),
  ∀ (mD12 :
      (s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8 = 4),
  ∀ (hctor :
      tbl.ctor = Store.fld (x4.env.ews.getD pT 0#64) 0 32),
  ∀ (hnpT :
      tbl.numParams = Store.fld (x4.env.ews.getD (pT + 1) 0#64) 0 32),
  ∀ (hnfT :
      tbl.numFields = Store.fld (x4.env.ews.getD pT 0#64) 32 32),
  ∀ (targs :
      List Handle),
  ∀ (hta :
      Red.appArgsAccS σ4.store wtb [] = some targs),
  ∀ (htlen :
      targs.length = kt),
  ∀ (lus' :
      List Handle),
  ∀ (hvlus' :
      σ4.store.viewLs? us' = some lus'),
  ∀ (hwus' :
      u64At x4.img.us (us' + 2) = BitVec.ofNat 64 lus'.length),
  ∀ (hus'32 :
      us' < 2 ^ 32),
  ∀ (hlus'33 :
      lus'.length < 2 ^ 33),
  ∀ (hus'2 :
      us' + 4 ≤ x4.img.us.length),
  ∀ (hlsn :
      σ4.store.lsLen? us' = some lus'.length),
  ∀ (hltT :
      ListAt x4.env.ews x4.env.et (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) cvT.lps),
  ∀ (hlcC :
      ListAt ws lim (Store.fld (ws.getD (o + 1) 0#64) 32 32) cvF2.lps),
  ∀ (r_entry_g3_i8 :
      Bool),
  ∀ (r_entry_g3_i9 :
      (s6.regs.rax.toBitVec == 0#64) = false),
  ∀ (r_entry_g3_i10 :
      Bool),
  ∀ (hzeta :
      (BitVec.setWidth 32 (x4.env.ews.getD ((s6.regs.rdx.toBitVec - x4.env.eb).toNat / 8) 0#64) &&& 65536#32 == 0#32) =
        false),
  ∀ (hce :
      BitVec.setWidth 64 (BitVec.setWidth 32 (x4.env.ews.getD ((s6.regs.rax.toBitVec - x4.env.eb).toNat / 8) 0#64)) =
        BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)),
  ∀ (hpe :
      BitVec.setWidth 64
          (BitVec.setWidth 32 (x4.env.ews.getD ((s6.regs.rax.toBitVec + 8#64 - x4.env.eb).toNat / 8) 0#64)) =
        s5.regs.rax.toBitVec),
  @wpS r_entry_g3_i0
    (@List.cons Directive
      (@Kraken.Directive.instr Instr ConstExpr
        (Instr.regular Width.W64 Width.W32
          (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32))
            (@Operand.regOrMem Width.W32
              (@RegOrMem.mem Width.W32
                (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.rsi)) (@none AddrIndex)
                  ↑(@OfNat.ofNat Int64 (nat_lit 0) (@Int64.instOfNat (nat_lit 0)))))))))
      (@List.cons Directive
        (@Kraken.Directive.instr Instr ConstExpr
          (Instr.regular Width.W64 Width.W64
            (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64))
              (@Operand.regOrMem Width.W64
                (@RegOrMem.mem Width.W64
                  (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.rbp)) (@none AddrIndex)
                    ↑(@OfNat.ofNat Int64 (nat_lit 64) (@Int64.instOfNat (nat_lit 64)))))))))
        (@List.cons Directive
          (@Kraken.Directive.instr Instr ConstExpr
            (Instr.regular Width.W64 Width.W64
              (@Operation.cmp Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))
                (@Operand.regOrMem Width.W64
                  (@RegOrMem.mem Width.W64
                    (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.r15))
                      (@some AddrIndex (AddrIndex.mk Reg64.rdi Width.W32))
                      ↑(@OfNat.ofNat Int64 (nat_lit 8) (@Int64.instOfNat (nat_lit 8)))))))))
          (@List.cons Directive
            (@Kraken.Directive.instr Instr ConstExpr
              (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz "struct_eta_full__false")))
            (@List.cons Directive
              (@Kraken.Directive.instr Instr ConstExpr
                (Instr.regular Width.W64 Width.W32
                  (@Operation.cmp Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32))
                    (@Operand.regOrMem Width.W32
                      (@RegOrMem.mem Width.W32
                        (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.r13)) (@none AddrIndex)
                          ↑(@OfNat.ofNat Int64 (nat_lit 0) (@Int64.instOfNat (nat_lit 0)))))))))
              (@List.cons Directive
                (@Kraken.Directive.instr Instr ConstExpr
                  (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz "struct_eta_full__false")))
                (@List.nil Directive)))))))
    (fun s' =>
      @Runs r_entry_g3_i0
        (@Host.addrOf (@XHost.toHost r_entry_g3_i0)
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@List.length Directive b0)))
        s'
        (@Cuts.Tgt r_entry_g3_i0 (Cut (@KView.withEnv r_entry_g3_i0 W)) (@cuts r_entry_g3_i0 W K n x R ra t)
          (@Contract.Outcome (KArgs (@KView.withEnv r_entry_g3_i0 W) HHD)
            (@structEtaFullC (@KView.withEnv r_entry_g3_i0 W) r_entry_g3_i0 K n)
            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x R ra t)
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))))
    (fun a s' =>
      @Runs r_entry_g3_i0 a s'
        (@Cuts.Tgt r_entry_g3_i0 (Cut (@KView.withEnv r_entry_g3_i0 W)) (@cuts r_entry_g3_i0 W K n x R ra t)
          (@Contract.Outcome (KArgs (@KView.withEnv r_entry_g3_i0 W) HHD)
            (@structEtaFullC (@KView.withEnv r_entry_g3_i0 W) r_entry_g3_i0 K n)
            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x R ra t)
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))))
    (MachineData.mk
      (Reg64s.mk s6.regs.rax
        (UInt64.ofBitVec
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) s.regs.rdi.toBitVec)))
        s6.regs.rcx s6.regs.rdx
        (UInt64.ofBitVec
          (@HAdd.hAdd Width.W64.type Width.W64.type Width.W64.type
            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rcx.toBitVec
            (@HMul.hMul Width.W64.type (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              Width.W64.type (@instHMul Width.W64.type (@BitVec.instMul Width.W64.bits))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                  (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).ews
                      (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd Width.W64.type
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                              (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rdx.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                      (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd Width.W64.type
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                              (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rdx.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
        s6.regs.rdi
        (UInt64.ofBitVec
          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s.regs.rsp.toBitVec
            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
        (UInt64.ofBitVec
          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s.regs.rsp.toBitVec
            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
        s6.regs.r8 s6.regs.r9 s6.regs.r10 s6.regs.r11
        (UInt64.ofBitVec
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
              (@KImg.img (@KView.withEnv r_entry_g3_i0 W) (@KArgs.x (@KView.withEnv r_entry_g3_i0 W) HHD x)).us
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) s1.regs.rdx.toBitVec)
                (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
        (UInt64.ofBitVec
          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s2.regs.rdx.toBitVec
            (@HMul.hMul (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@instHMul (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (@BitVec.instMul (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                  (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) ws
                      (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s2.regs.rax.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            base))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                      (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s2.regs.rax.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            base))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
        s.regs.r14 s.regs.r15)
      s6.zmms
      (@Flags.sub Width.W64
        (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).ews
              (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                    (@HAdd.hAdd Width.W64.type (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      Width.W64.type (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                    (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).eb))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
        s5.regs.rax.toBitVec)
      false s6.dmem)
    ((pointsTo64
            (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
              s.regs.rsp.toBitVec
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))))
            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).ews
                    (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                      (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          (@HAdd.hAdd Width.W64.type
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                          (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).eb))
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                    (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                      (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          (@HAdd.hAdd Width.W64.type
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                          (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).eb))
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))).sepConj
        ((((Heap.pointsToWords32 s.regs.r15.toBitVec (@KImg.img (@KView.withEnv r_entry_g3_i0 W) x4).us).sepConj
                  ((pointsTo64
                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.r14.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 72) (instOfNatNat (nat_lit 72)))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@KImg.img (@KView.withEnv r_entry_g3_i0 W) x4).top)).sepConj
                    ((pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@KImg.img (@KView.withEnv r_entry_g3_i0 W) x4).limit)).sepConj <| (pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 88) (instOfNatNat (nat_lit 88)))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@KImg.img (@KView.withEnv r_entry_g3_i0 W) x4).limit (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))).sepConj <|
                      ((HotCellsApp2 s.regs.r14.toBitVec (@KImg.img (@KView.withEnv r_entry_g3_i0 W) x4).tapp).sepConj
                        ((HotCellsLam2 s.regs.r14.toBitVec
                              (@KImg.img (@KView.withEnv r_entry_g3_i0 W) x4).tlam).sepConj
                          (HotCellsPi2 s.regs.r14.toBitVec
                            (@KImg.img (@KView.withEnv r_entry_g3_i0 W) x4).tpi)))))).sepConj
              (((@KView.withEnv r_entry_g3_i0 W).T.cells s.regs.r14.toBitVec
                    (@KImg.tv (@KView.withEnv r_entry_g3_i0 W) x4)).sepConj
                (((pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 1248) (instOfNatNat (nat_lit 1248)))))
                          (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).eb).sepConj
                      ((pointsTo64
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s.regs.r14.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 1256) (instOfNatNat (nat_lit 1256)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).eb
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                  (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).et)))).sepConj
                        ((pointsTo64
                              (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                s.regs.r14.toBitVec
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@OfNat.ofNat Nat (nat_lit 1264) (instOfNatNat (nat_lit 1264)))))
                              (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).eb
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                    (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                    (@List.length (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).ews))))).sepConj
                          ((pointsTo64
                                (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                  s.regs.r14.toBitVec
                                  (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@OfNat.ofNat Nat (nat_lit 536) (instOfNatNat (nat_lit 536)))))
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).n)).sepConj
                            ((pointsTo64
                                  (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    s.regs.r14.toBitVec
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 544) (instOfNatNat (nat_lit 544)))))
                                  (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).rb
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                        (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).rt)))).sepConj
                              ((pointsTo64
                                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                      s.regs.r14.toBitVec
                                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                        (@OfNat.ofNat Nat (nat_lit 1392) (instOfNatNat (nat_lit 1392)))))
                                    (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).rb).sepConj
                                ((pointsTo64
                                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                        s.regs.r14.toBitVec
                                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                          (@OfNat.ofNat Nat (nat_lit 1400) (instOfNatNat (nat_lit 1400)))))
                                      (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).ob).sepConj
                                  ((pointsTo64
                                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@instHAdd
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@BitVec.instAdd
                                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                          s.regs.r14.toBitVec
                                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                            (@OfNat.ofNat Nat (nat_lit 1448) (instOfNatNat (nat_lit 1448)))))
                                        (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).mb).sepConj
                                    ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).eb
                                          (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).ews).sepConj
                                      ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).ob
                                            (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).ows).sepConj
                                        ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).mb
                                              (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).mws).sepConj
                                          (pointsToWords64 (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).rb
                                            (@KImg.env (@KView.withEnv r_entry_g3_i0 W) x4).rws)))))))))))).sepConj
                  ((Store.pointsToWords32
                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.r14.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 8192) (instOfNatNat (nat_lit 8192)))))
                        (@KImg.hs (@KView.withEnv r_entry_g3_i0 W) x4)).sepConj
                    ((@KView.withEnv r_entry_g3_i0 W).keptCells s.regs.r14.toBitVec s.regs.r15.toBitVec
                      (@KImg.kept (@KView.withEnv r_entry_g3_i0 W) x4)))))).sepConj
          (((pointsTo64
                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.r14.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))))
                    (@KArgs.lim (@KView.withEnv r_entry_g3_i0 W) HHD x)).sepConj
                ((pointsTo64
                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.r14.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) φ4)).sepConj
                  (pointsTo64
                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.r14.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 1240) (instOfNatNat (nat_lit 1240)))))
                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@KArgs.e (@KView.withEnv r_entry_g3_i0 W) HHD x).toNat)))).sepConj
            ((memRegion (@KArgs.lo (@KView.withEnv r_entry_g3_i0 W) HHD x)
                  (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat)
                    (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.rsp.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
                    (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@KArgs.lo (@KView.withEnv r_entry_g3_i0 W) HHD x)))).sepConj
              ((pointsTo64
                    (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.rsp.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 72) (instOfNatNat (nat_lit 72)))))
                    (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                      (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                        (@KImg.img (@KView.withEnv r_entry_g3_i0 W) x4).us
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            s5.regs.rdx.toBitVec)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                ((pointsTo64
                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.rsp.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))
                      (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                        (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                          (@KImg.img (@KView.withEnv r_entry_g3_i0 W) x4).us
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              s5.regs.rdx.toBitVec)
                            (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                  ((pointsTo64
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.rsp.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s5.regs.rax.toBitVec).sepConj
                    ((pointsTo64
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.rsp.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 48) (instOfNatNat (nat_lit 48)))))
                          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                              s4.regs.rax.toBitVec))).sepConj
                      ((pointsTo64
                            (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s.regs.rsp.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))
                            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                                (@KImg.img (@KView.withEnv r_entry_g3_i0 W)
                                    (@KArgs.x (@KView.withEnv r_entry_g3_i0 W) HHD x)).us
                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                  (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    s1.regs.rdx.toBitVec)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                        ((pointsTo64
                              (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                s.regs.rsp.toBitVec
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@OfNat.ofNat Nat (nat_lit 88) (instOfNatNat (nat_lit 88)))))
                              s1.regs.rax.toBitVec).sepConj
                          ((pointsTo64
                                (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                  s.regs.rsp.toBitVec
                                  (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@OfNat.ofNat Nat (nat_lit 96) (instOfNatNat (nat_lit 96)))))
                                s.regs.rdx.toBitVec).sepConj
                            ((pointsTo64
                                  (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    s.regs.rsp.toBitVec
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104)))))
                                  (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                    (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                      s.regs.rsi.toBitVec))).sepConj
                              ((pointsTo64
                                    (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                      s.regs.rsp.toBitVec
                                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                        (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
                                    s.regs.r13.toBitVec).sepConj
                                ((pointsTo64
                                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                        s.regs.rsp.toBitVec
                                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                          (@OfNat.ofNat Nat (nat_lit 24) (instOfNatNat (nat_lit 24)))))
                                      s.regs.r12.toBitVec).sepConj
                                  ((pointsTo64
                                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@instHSub
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@BitVec.instSub
                                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                          s.regs.rsp.toBitVec
                                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                            (@OfNat.ofNat Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))))
                                        s.regs.rbp.toBitVec).sepConj
                                    ((pointsTo64
                                          (@HSub.hSub
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@instHSub
                                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                              (@BitVec.instSub
                                                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                            s.regs.rsp.toBitVec
                                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                              (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                                          s.regs.rbx.toBitVec).sepConj
                                      ((pointsTo64 s.regs.rsp.toBitVec ra.toBitVec).sepConj R))))))))))))))))).Satisfies

set_option linter.unusedVariables false in
/-- The goal of `r_entry_pf` before the count reads (`xrun hk` of the three joins), with every hypothesis of that point bound in order. -/
def r_entry_G4 : Prop :=
  ∀ [r_entry_g4_i0 :
      XHost],
  ∀ (W :
      KView),
  ∀ (K :
      EnvV → Nat → Bool → KnotH),
  ∀ {k :
      Nat},
  ∀ (hk :
      XInfixAt code k),
  ∀ (n :
      Nat),
  ∀ (hK :
      KnotMeets W.withEnv K n),
  ∀ (hSL :
      F5.Spine.spineLenC2.Meets 0 (Kraken.label! "spine_len")),
  ∀ (hEF :
      Env.envFindC.Meets 0 (Kraken.label! "env_find")),
  ∀ (hET :
      Env.envFindTableC.Meets 0 (Kraken.label! "env_find_table")),
  ∀ (x :
      KArgs W.withEnv HHD),
  ∀ (R :
      SepProp),
  ∀ (ra :
      Int64),
  ∀ (t :
      MachineData),
  ∀ (s :
      MachineData),
  ∀ (m :
      DataMem),
  ∀ (hmem :
      m ⊨
        s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (KCells W.withEnv x.S x.B x.x ∗
              KnotWords x.S x.lim x.φ x.e ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
            R),
  ∀ (hsp :
      s.regs.rsp = t.regs.rsp),
  ∀ (hsaved :
      Kraken.X64.SysV.SavedRegs t s),
  ∀ (hdf :
      s.df = false),
  ∀ (hkept :
      Kept t s),
  ∀ (hal :
      s.regs.rsp.toBitVec.toNat % 16 = 8),
  ∀ (h14 :
      s.regs.r14.toBitVec = x.S),
  ∀ (h15 :
      s.regs.r15.toBitVec = x.B),
  ∀ (hdi :
      s.regs.rdi.toBitVec.toNat = x.a.a),
  ∀ (hsi :
      s.regs.rsi.toBitVec.toNat = x.a.b),
  ∀ (hdx :
      s.regs.rdx.toBitVec.toNat = x.a.d),
  ∀ (hla :
      LiveE x.σ.store x.a.a),
  ∀ (hlb :
      LiveE x.σ.store x.a.b),
  ∀ (hrep :
      KRep W.withEnv x.fe x.x x.σ),
  ∀ (hφn :
      x.φ ≤ n),
  ∀ (hφt :
      x.φ ≤ fuelTop),
  ∀ (hlim :
      x.lo.toNat + cStackSlack ≤ x.lim.toNat),
  ∀ (hacc :
      KAcc W.withEnv x.S x.B x.x),
  ∀ (harea :
      StackArea x.lo s.regs.rsp.toBitVec),
  ∀ (ha32 :
      x.a.a < 2 ^ 32),
  ∀ (hb32 :
      x.a.b < 2 ^ 32),
  ∀ (hcs :
      cStackSlack = 1048576),
  ∀ (hSw :
      WrOK s.regs.r14.toBitVec 4096),
  ∀ (hg :
      s.regs.rsp.toBitVec.ult x.lim = false),
  ∀ (hge :
      x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat),
  ∀ (h104 :
      x.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat),
  ∀ (h112 :
      x.lo.toNat + 112 ≤ s.regs.rsp.toBitVec.toNat),
  ∀ (hsr :
      RdOK (s.regs.rsp.toBitVec - 104#64) (104 + 8)),
  ∀ (hsw :
      WrOK (s.regs.rsp.toBitVec - 104#64) (104 + 8)),
  ∀ (hr104 :
      (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104),
  ∀ (harea' :
      StackArea x.lo (s.regs.rsp.toBitVec - 104#64 - 8#64)),
  ∀ (hal' :
      (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0),
  ∀ (hlo8 :
      x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat),
  ∀ (hsA :
      StoreAcc2 x.B x.S x.x.img),
  ∀ (hB :
      RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length)),
  ∀ (hspb :
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec),
  ∀ (hbxr :
      s.regs.rbx = t.regs.rbx),
  ∀ (hbpr :
      s.regs.rbp = t.regs.rbp),
  ∀ (h12r :
      s.regs.r12 = t.regs.r12),
  ∀ (h13r :
      s.regs.r13 = t.regs.r13),
  ∀ (h14r :
      s.regs.r14 = t.regs.r14),
  ∀ (h15r :
      s.regs.r15 = t.regs.r15),
  ∀ (h14t :
      t.regs.r14.toBitVec = x.S),
  ∀ (h15t :
      t.regs.r15.toBitVec = x.B),
  ∀ (hget :
      x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat),
  ∀ (hareat :
      StackArea x.lo t.regs.rsp.toBitVec),
  ∀ (hφ64 :
      x.φ < 2 ^ 64),
  ∀ (s1 :
      MachineData),
  ∀ (na :
      Nat),
  ∀ (hh1 :
      Nat),
  ∀ (hn1 :
      Red.numArgsS x.σ.store x.a.a 0 = some na),
  ∀ (hfn1 :
      Red.appFnS x.σ.store x.a.a = some hh1),
  ∀ (hrax1 :
      (afterCall
                  {
                    regs :=
                      { rax := s.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s.regs.rcx, rdx := s.regs.rdx,
                        rsi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                        rdi := s.regs.rdi, rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s.regs.r8, r9 := s.regs.r9,
                        r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
                    zmms := s.zmms, status := Flags.sub (s.regs.rsp.toBitVec - 32#64) 72#64, df := s.df, dmem := s.dmem }
                  s1).regs.rax.toBitVec.toNat =
        na),
  ∀ (hrdx1 :
      (afterCall
                  {
                    regs :=
                      { rax := s.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s.regs.rcx, rdx := s.regs.rdx,
                        rsi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                        rdi := s.regs.rdi, rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s.regs.r8, r9 := s.regs.r9,
                        r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
                    zmms := s.zmms, status := Flags.sub (s.regs.rsp.toBitVec - 32#64) 72#64, df := s.df, dmem := s.dmem }
                  s1).regs.rdx.toBitVec.toNat =
        hh1),
  ∀ (hhv1 :
      (x.σ.store.viewE? hh1).isSome = true),
  ∀ (hp1 :
      2 ≤ hh1),
  ∀ (hw2 :
      hh1 + 3 ≤ x.x.img.us.length),
  ∀ (hh32 :
      hh1 < 2 ^ 32),
  ∀ (hax1' :
      s1.regs.rax.toBitVec.toNat = na),
  ∀ (hdx1' :
      s1.regs.rdx.toBitVec.toNat = hh1),
  ∀ (hhl :
      hh1 < x.x.img.us.length),
  ∀ (c :
      Handle),
  ∀ (us :
      Handle),
  ∀ (hv1 :
      x.σ.store.viewE? hh1 = some (NodeE.const c us)),
  ∀ (htag1 :
      Store.fld (hdrAt x.x.img.us hh1) 0 8 = tagOf (Node.e (NodeE.const c us))),
  ∀ (hfl1 :
      FieldsOK2 x.x.img.us hh1 (Node.e (NodeE.const c us))),
  ∀ (htv1 :
      BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD hh1 0#32)) =
        BitVec.ofNat 32 (tagOf (Node.e (NodeE.const c us)))),
  ∀ (hb :
      BitVec.ofNat 32 (tagOf (Node.e (NodeE.const c us))) = 4#32),
  ∀ (vc :
      NodeN),
  ∀ (hvc :
      x.σ.store.node? c = some (Node.n vc)),
  ∀ (hc32 :
      c < 2 ^ 32),
  ∀ (hpk :
      u64At x.x.img.us (hh1 + 2) = pack c us),
  ∀ (hrc :
      (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = c),
  ∀ (s2 :
      MachineData),
  ∀ (φ2 :
      Nat),
  ∀ (hφ2 :
      φ2 ≤ x.φ),
  ∀ (r_entry_g4_i1 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.rdi =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.rdi),
  ∀ (r_entry_g4_i2 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.r9 =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.r9),
  ∀ (r_entry_g4_i3 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.r10 =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.r10),
  ∀ (r_entry_g4_i4 :
      (afterCall
              (MachineData.mk
                (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                  (UInt64.ofBitVec
                    (BitVec.setWidth 64
                      (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                  s1.regs.rdx s1.regs.rsi
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                  (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                  s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                  (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                  s.regs.r13 s.regs.r14 s.regs.r15)
                s1.zmms
                (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                  4#32)
                false s1.dmem)
              s2).regs.r11 =
        (MachineData.mk
              (Reg64s.mk s1.regs.rax (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))
                (UInt64.ofBitVec
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))))
                s1.regs.rdx s1.regs.rsi
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)))
                (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64)) (UInt64.ofBitVec (s.regs.rsp.toBitVec - 104#64))
                s1.regs.r8 s1.regs.r9 s1.regs.r10 s1.regs.r11
                (UInt64.ofBitVec (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)))
                s.regs.r13 s.regs.r14 s.regs.r15)
              s1.zmms
              (Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                4#32)
              false s1.dmem).regs.r11),
  ∀ (hER :
      Env.EnvRep x.σ.store x.fe x.x.img x.x.env),
  ∀ (base :
      BitVec 64),
  ∀ (ws :
      List (BitVec 64)),
  ∀ (lim :
      Nat),
  ∀ (o :
      Nat),
  ∀ (Oth :
      SepProp),
  ∀ (hraxN :
      (afterCall
                  {
                    regs :=
                      { rax := s1.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx :=
                          {
                            toBitVec :=
                              BitVec.setWidth 64
                                (BitVec.setWidth 32
                                  (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                        rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                        rdi :=
                          { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                        rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                        r10 := s1.regs.r10, r11 := s1.regs.r11,
                        r12 :=
                          { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                        r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                    zmms := s1.zmms,
                    status :=
                      Flags.sub
                        (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) 4#32,
                    dmem := s1.dmem }
                  s2).regs.rax.toBitVec.toNat =
        base.toNat + 8 * o),
  ∀ (hdxN :
      (afterCall
                {
                  regs :=
                    { rax := s1.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                      rdi := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                      r10 := s1.regs.r10, r11 := s1.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s1.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s1.dmem }
                s2).regs.rdx.toBitVec =
        base),
  ∀ (hlim' :
      lim ≤ ws.length),
  ∀ (hbg :
      base.toNat + 8 * ws.length ≤ 2 ^ 64),
  ∀ (hb0 :
      0 < base.toNat),
  ∀ (hOr :
      base = x.x.env.eb ∧ ws = x.x.env.ews ∧ lim = x.x.env.et ∨ base = x.x.env.rb ∧ ws = x.x.env.rws ∧ lim = x.x.env.rt),
  ∀ (hEC :
      EnvCells s.regs.r14.toBitVec x.x.env = base ↦₆₄* ws ∗ Oth),
  ∀ (hEA_r_entry_g4_s5 :
      EnvAcc x.x.env),
  ∀ (hraxN' :
      s2.regs.rax.toBitVec.toNat = base.toNat + 8 * o),
  ∀ (hrb :
      RdOK base (8 * ws.length)),
  ∀ (ho6 :
      o + 6 ≤ lim),
  ∀ (hEnv :
      W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env = base ↦₆₄* ws ∗ Oth),
  ∀ (i0 :
      (s2.regs.rax.toBitVec - base).toNat / 8 = o),
  ∀ (i12 :
      (s2.regs.rax.toBitVec + 12#64 - base).toNat / 8 = o + 1),
  ∀ (m12 :
      (s2.regs.rax.toBitVec + 12#64 - base).toNat % 8 = 4),
  ∀ (i24 :
      (s2.regs.rax.toBitVec + 24#64 - base).toNat / 8 = o + 3),
  ∀ (i28 :
      (s2.regs.rax.toBitVec + 28#64 - base).toNat / 8 = o + 3),
  ∀ (m28 :
      (s2.regs.rax.toBitVec + 28#64 - base).toNat % 8 = 4),
  ∀ (r_entry_g4_i6 :
      Bool),
  ∀ (r_entry_g4_i7 :
      (s2.regs.rax.toBitVec == 0#64) = false),
  ∀ (hb5 :
      BitVec.setWidth 8 (ws.getD o 0#64) = 5#8),
  ∀ (heq :
      s1.regs.rax.toBitVec =
        BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64 >>> (8 * 4))) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64))),
  ∀ (cvF2 :
      CValH),
  ∀ (np :
      Nat),
  ∀ (nf :
      Nat),
  ∀ (T0 :
      Handle),
  ∀ (hfv :
      EnvV.findV x.σ.store x.fe c = some (CInfoH.ctorInfo cvF2 np nf T0)),
  ∀ (hfa2 :
      CRecAt x.x.env (CInfoH.ctorInfo cvF2 np nf T0)
        (afterCall
                {
                  regs :=
                    { rax := s1.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                      rdi := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                      r10 := s1.regs.r10, r11 := s1.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s1.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s1.dmem }
                s2).regs.rax.toBitVec
        (afterCall
                {
                  regs :=
                    { rax := s1.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s1.regs.rdx, rsi := s1.regs.rsi,
                      rdi := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s1.regs.r8, r9 := s1.regs.r9,
                      r10 := s1.regs.r10, r11 := s1.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s1.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s1.dmem }
                s2).regs.rdx.toBitVec),
  ∀ (hcr :
      CRecOK ws lim o (CInfoH.ctorInfo cvF2 np nf T0)),
  ∀ (hnp :
      Store.fld (ws.getD (o + 3) 0) 0 32 = np),
  ∀ (hnf :
      Store.fld (ws.getD (o + 3) 0) 32 32 = nf),
  ∀ (hT :
      Store.fld (ws.getD (o + 2) 0) 32 32 = T0),
  ∀ (hna' :
      na = np + nf),
  ∀ (aargs :
      List Handle),
  ∀ (haa :
      Red.appArgsAccS x.σ.store x.a.a [] = some aargs),
  ∀ (s3 :
      MachineData),
  ∀ (tb :
      Handle),
  ∀ (σ3 :
      RState),
  ∀ (x3 :
      KImg W.withEnv),
  ∀ (φ3 :
      Nat),
  ∀ (hrep3 :
      KRep W.withEnv (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).fe x3 σ3),
  ∀ (hgeo3 :
      KGeom W.withEnv (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).x x3),
  ∀ (hext3 :
      (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).σ.store.Ext σ3.store),
  ∀ (hφ3 :
      φ3 ≤ (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).φ),
  ∀ (hext3_pk :
      ConLecheX86.F2.Prove.F7.KPadsKept (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).σ.store σ3.store (KArgs.mk x.S x.B x.fe x.x x.σ φ2 x.e x.lo x.lim (HFD.mk x.a.b true x.a.d)).x.img x3.img),
  ∀ (hrax3 :
      (afterCall
                    {
                      regs :=
                        { rax := s2.regs.rax,
                          rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                          rcx :=
                            {
                              toBitVec :=
                                BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) },
                          rdx := s.regs.rdx, rsi := { toBitVec := 1#64 },
                          rdi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                          rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                          rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s2.regs.r8, r9 := s2.regs.r9,
                          r10 := s2.regs.r10, r11 := s2.regs.r11,
                          r12 :=
                            { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                          r13 :=
                            {
                              toBitVec :=
                                s2.regs.rdx.toBitVec +
                                  BitVec.setWidth 64
                                      (BitVec.setWidth 32
                                        (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                          (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                    8#64 },
                          r14 := s.regs.r14, r15 := s.regs.r15 },
                      zmms := s2.zmms,
                      status :=
                        Flags.sub s1.regs.rax.toBitVec
                          (BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (ws.getD ((s2.regs.rax.toBitVec + 28#64 - base).toNat / 8) 0#64 >>>
                                  (8 * ((s2.regs.rax.toBitVec + 28#64 - base).toNat % 8)))) +
                            BitVec.setWidth 64
                              (BitVec.setWidth 32 (ws.getD ((s2.regs.rax.toBitVec + 24#64 - base).toNat / 8) 0#64))),
                      dmem := s2.dmem }
                    s3).noMem.regs.rax.toBitVec.toNat =
        tb),
  ∀ (hltb :
      LiveE σ3.store tb),
  ∀ (hmi :
      (K x.fe n x.e).inferIO x.a.d x.a.b x.σ = Except.ok (tb, σ3)),
  ∀ (htb32 :
      tb < 2 ^ 32),
  ∀ (henv3 :
      x3.env = x.x.env),
  ∀ (s4 :
      MachineData),
  ∀ (wtb :
      Handle),
  ∀ (σ4 :
      RState),
  ∀ (x4 :
      KImg W.withEnv),
  ∀ (φ4 :
      Nat),
  ∀ (hmw :
      (K (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).fe n
              (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).e).whnf
          (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).a.d
          (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).a.i
          (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).σ =
        Except.ok (wtb, σ4)),
  ∀ (hrep4 :
      KRep W.withEnv (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).fe x4 σ4),
  ∀ (hgeo4 :
      KGeom W.withEnv (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).x x4),
  ∀ (hext4 :
      (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).σ.store.Ext σ4.store),
  ∀ (hφ4 :
      φ4 ≤ (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).φ),
  ∀ (hext4_pk :
      ConLecheX86.F2.Prove.F7.KPadsKept (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).σ.store σ4.store (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).x.img x4.img),
  ∀ (hrax4 :
      (afterCall
                    {
                      regs :=
                        { rax := s3.regs.rax,
                          rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                          rcx := s3.regs.rcx, rdx := s3.regs.rdx, rsi := s.regs.rdx,
                          rdi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec) },
                          rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                          rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s3.regs.r8, r9 := s3.regs.r9,
                          r10 := s3.regs.r10, r11 := s3.regs.r11,
                          r12 :=
                            { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                          r13 :=
                            {
                              toBitVec :=
                                s2.regs.rdx.toBitVec +
                                  BitVec.setWidth 64
                                      (BitVec.setWidth 32
                                        (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                          (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                    8#64 },
                          r14 := s.regs.r14, r15 := s.regs.r15 },
                      zmms := s3.zmms, status := s3.status, dmem := s3.dmem }
                    s4).noMem.regs.rax.toBitVec.toNat =
        wtb),
  ∀ (hlwtb :
      LiveE σ4.store wtb),
  ∀ (hwtb32 :
      wtb < 2 ^ 32),
  ∀ (henv4 :
      x4.env = x.x.env),
  ∀ (hacc4 :
      KAcc W.withEnv x.S x.B x4),
  ∀ (hsA4 :
      StoreAcc2 x.B x.S x4.img),
  ∀ (hB4 :
      RdOK s.regs.r15.toBitVec (4 * x4.img.us.length)),
  ∀ (hEA4 :
      EnvAcc x4.env),
  ∀ (hre4 :
      RdOK x4.env.eb (8 * x4.env.ews.length)),
  ∀ (hgeo34 :
      KGeom W.withEnv x.x x4),
  ∀ (hext34 :
      x.σ.store.Ext σ4.store),
  ∀ (hφ42 :
      φ4 ≤ x.φ),
  ∀ (hext34_pk :
      ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ4.store x.x.img x4.img),
  ∀ (hfs :
      EnvV.findV σ4.store x.fe c = EnvV.findV x.σ.store x.fe c),
  ∀ (hgo :
      structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
        StructEtaFull.W x.e (K x.fe n x.e) x.fe x.a.d x.a.b c cvF2 us aargs wtb σ4),
  ∀ (s5 :
      MachineData),
  ∀ (kt :
      Nat),
  ∀ (hw5 :
      Nat),
  ∀ (hn5 :
      Red.numArgsS σ4.store wtb 0 = some kt),
  ∀ (hfn5 :
      Red.appFnS σ4.store wtb = some hw5),
  ∀ (hrax5 :
      (afterCall
                  {
                    regs :=
                      { rax := s4.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s4.regs.rcx, rdx := s4.regs.rdx, rsi := s4.regs.rsi,
                        rdi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec) },
                        rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s4.regs.r8, r9 := s4.regs.r9,
                        r10 := s4.regs.r10, r11 := s4.regs.r11,
                        r12 :=
                          { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                        r13 :=
                          {
                            toBitVec :=
                              s2.regs.rdx.toBitVec +
                                BitVec.setWidth 64
                                    (BitVec.setWidth 32
                                      (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                        (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                  8#64 },
                        r14 := s.regs.r14, r15 := s.regs.r15 },
                    zmms := s4.zmms, status := s4.status, dmem := s4.dmem }
                  s5).regs.rax.toBitVec.toNat =
        kt),
  ∀ (hrdx5 :
      (afterCall
                  {
                    regs :=
                      { rax := s4.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s4.regs.rcx, rdx := s4.regs.rdx, rsi := s4.regs.rsi,
                        rdi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec) },
                        rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s4.regs.r8, r9 := s4.regs.r9,
                        r10 := s4.regs.r10, r11 := s4.regs.r11,
                        r12 :=
                          { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                        r13 :=
                          {
                            toBitVec :=
                              s2.regs.rdx.toBitVec +
                                BitVec.setWidth 64
                                    (BitVec.setWidth 32
                                      (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                        (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                  8#64 },
                        r14 := s.regs.r14, r15 := s.regs.r15 },
                    zmms := s4.zmms, status := s4.status, dmem := s4.dmem }
                  s5).regs.rdx.toBitVec.toNat =
        hw5),
  ∀ (hhv5 :
      (σ4.store.viewE? hw5).isSome = true),
  ∀ (hpw :
      2 ≤ hw5),
  ∀ (hw2w :
      hw5 + 3 ≤ x4.img.us.length),
  ∀ (hhw32 :
      hw5 < 2 ^ 32),
  ∀ (hax5' :
      s5.regs.rax.toBitVec.toNat = kt),
  ∀ (hdx5' :
      s5.regs.rdx.toBitVec.toNat = hw5),
  ∀ (hhlw :
      hw5 < x4.img.us.length),
  ∀ (T :
      Handle),
  ∀ (us' :
      Handle),
  ∀ (hvw :
      σ4.store.viewE? hw5 = some (NodeE.const T us')),
  ∀ (htagw :
      Store.fld (hdrAt x4.img.us hw5) 0 8 = tagOf (Node.e (NodeE.const T us'))),
  ∀ (hflw :
      FieldsOK2 x4.img.us hw5 (Node.e (NodeE.const T us'))),
  ∀ (htvw :
      BitVec.setWidth 32 (BitVec.setWidth 8 (x4.img.us.getD hw5 0#32)) =
        BitVec.ofNat 32 (tagOf (Node.e (NodeE.const T us')))),
  ∀ (hbw :
      BitVec.ofNat 32 (tagOf (Node.e (NodeE.const T us'))) = 4#32),
  ∀ (vT :
      NodeN),
  ∀ (hvT :
      σ4.store.node? T = some (Node.n vT)),
  ∀ (hT32 :
      T < 2 ^ 32),
  ∀ (hpkw :
      u64At x4.img.us (hw5 + 2) = pack T us'),
  ∀ (hrT :
      (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = T),
  ∀ (hEA :
      EnvAcc x.x.env),
  ∀ (hre :
      RdOK x.x.env.eb (8 * x.x.env.ews.length)),
  ∀ (hER4 :
      Env.EnvRep σ4.store x.fe x4.img x4.env),
  ∀ (s6 :
      MachineData),
  ∀ (tbl :
      ProjTableH),
  ∀ (hft :
      EnvV.findTableV σ4.store x.fe T = some tbl),
  ∀ (pT :
      Nat),
  ∀ (cT :
      CInfoH),
  ∀ (hrcx :
      (afterCall
                {
                  regs :=
                    { rax := s5.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s5.regs.rdx,
                      rsi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      rdi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s5.regs.r8, r9 := s5.regs.r9,
                      r10 := s5.regs.r10, r11 := s5.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 :=
                        {
                          toBitVec :=
                            s2.regs.rdx.toBitVec +
                              BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                8#64 },
                      r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s5.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s5.dmem }
                s6).regs.rcx.toBitVec =
        x4.env.eb),
  ∀ (hrax6 :
      (afterCall
                {
                  regs :=
                    { rax := s5.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s5.regs.rdx,
                      rsi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      rdi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s5.regs.r8, r9 := s5.regs.r9,
                      r10 := s5.regs.r10, r11 := s5.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 :=
                        {
                          toBitVec :=
                            s2.regs.rdx.toBitVec +
                              BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                8#64 },
                      r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s5.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s5.dmem }
                s6).regs.rax.toBitVec =
        x4.env.eb + BitVec.ofNat 64 (8 * pT)),
  ∀ (hnameT :
      cT.cv.name = tbl.structName),
  ∀ (hp0 :
      0 < pT),
  ∀ (hpt :
      pT + tableWords tbl.numFields ≤ x4.env.et),
  ∀ (htab :
      tableAt x4.env.ews pT cT = tbl),
  ∀ (oT' :
      Nat),
  ∀ (hrdx6' :
      (afterCall
                {
                  regs :=
                    { rax := s5.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s5.regs.rdx,
                      rsi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      rdi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s5.regs.r8, r9 := s5.regs.r9,
                      r10 := s5.regs.r10, r11 := s5.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 :=
                        {
                          toBitVec :=
                            s2.regs.rdx.toBitVec +
                              BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                8#64 },
                      r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s5.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s5.dmem }
                s6).regs.rdx.toBitVec =
        x4.env.eb + BitVec.ofNat 64 (8 * oT')),
  ∀ (heg :
      0 < x4.env.eb.toNat ∧ x4.env.eb.toNat + 8 * x4.env.ews.length ≤ 2 ^ 64),
  ∀ (hetl :
      x4.env.et ≤ x4.env.ews.length),
  ∀ (ho6T' :
      oT' + 6 ≤ x4.env.et),
  ∀ (hrdx6 :
      (afterCall
                {
                  regs :=
                    { rax := s5.regs.rax,
                      rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                      rcx :=
                        {
                          toBitVec :=
                            BitVec.setWidth 64
                              (BitVec.setWidth 32
                                (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32))) },
                      rdx := s5.regs.rdx,
                      rsi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      rdi := { toBitVec := BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32) },
                      rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                      rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s5.regs.r8, r9 := s5.regs.r9,
                      r10 := s5.regs.r10, r11 := s5.regs.r11,
                      r12 := { toBitVec := BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) },
                      r13 :=
                        {
                          toBitVec :=
                            s2.regs.rdx.toBitVec +
                              BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                    (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                                      (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
                                8#64 },
                      r14 := s.regs.r14, r15 := s.regs.r15 },
                  zmms := s5.zmms,
                  status :=
                    Flags.sub (BitVec.setWidth 32 (BitVec.setWidth 8 (x4.img.us.getD s5.regs.rdx.toBitVec.toNat 0#32)))
                      4#32,
                  dmem := s5.dmem }
                s6).regs.rdx.toBitVec =
        x4.env.eb + BitVec.ofNat 64 (8 * oT')),
  ∀ (hcrT :
      CRecOK x4.env.ews x4.env.et oT' cT),
  ∀ (hkindT :
      kindOf x4.env.ews oT' = 4),
  ∀ (hc5 :
      c5Of x4.env.ews oT' = pT),
  ∀ (ho6T :
      oT' + 6 ≤ x4.env.et),
  ∀ (cvT :
      CValH),
  ∀ (capsF2 :
      IndCapsH),
  ∀ (hcrT' :
      CRecOK x4.env.ews x4.env.et oT' (CInfoH.indInfo cvT capsF2)),
  ∀ (hfT :
      EnvV.findV σ4.store x.fe T = some (CInfoH.indInfo cvT capsF2)),
  ∀ (hbit :
      BitIs (x4.env.ews.getD oT' 0) 16 capsF2.eta),
  ∀ (hrdxN :
      s6.regs.rdx.toBitVec.toNat = x4.env.eb.toNat + 8 * oT'),
  ∀ (htw :
      pT + 2 ≤ x4.env.et),
  ∀ (hraxN6 :
      s6.regs.rax.toBitVec.toNat = x4.env.eb.toNat + 8 * pT),
  ∀ (iD :
      (s6.regs.rdx.toBitVec - x4.env.eb).toNat / 8 = oT'),
  ∀ (iA :
      (s6.regs.rax.toBitVec - x4.env.eb).toNat / 8 = pT),
  ∀ (iA1 :
      (s6.regs.rax.toBitVec + 8#64 - x4.env.eb).toNat / 8 = pT + 1),
  ∀ (iA4 :
      (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat / 8 = pT),
  ∀ (mA4 :
      (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat % 8 = 4),
  ∀ (iD12 :
      (s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8 = oT' + 1),
  ∀ (mD12 :
      (s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8 = 4),
  ∀ (hctor :
      tbl.ctor = Store.fld (x4.env.ews.getD pT 0#64) 0 32),
  ∀ (hnpT :
      tbl.numParams = Store.fld (x4.env.ews.getD (pT + 1) 0#64) 0 32),
  ∀ (hnfT :
      tbl.numFields = Store.fld (x4.env.ews.getD pT 0#64) 32 32),
  ∀ (targs :
      List Handle),
  ∀ (hta :
      Red.appArgsAccS σ4.store wtb [] = some targs),
  ∀ (htlen :
      targs.length = kt),
  ∀ (lus' :
      List Handle),
  ∀ (hvlus' :
      σ4.store.viewLs? us' = some lus'),
  ∀ (hwus' :
      u64At x4.img.us (us' + 2) = BitVec.ofNat 64 lus'.length),
  ∀ (hus'32 :
      us' < 2 ^ 32),
  ∀ (hlus'33 :
      lus'.length < 2 ^ 33),
  ∀ (hus'2 :
      us' + 4 ≤ x4.img.us.length),
  ∀ (hlsn :
      σ4.store.lsLen? us' = some lus'.length),
  ∀ (hltT :
      ListAt x4.env.ews x4.env.et (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) cvT.lps),
  ∀ (hlcC :
      ListAt ws lim (Store.fld (ws.getD (o + 1) 0#64) 32 32) cvF2.lps),
  ∀ (r_entry_g4_i8 :
      Bool),
  ∀ (r_entry_g4_i9 :
      (s6.regs.rax.toBitVec == 0#64) = false),
  ∀ (r_entry_g4_i10 :
      Bool),
  ∀ (hzeta :
      (BitVec.setWidth 32 (x4.env.ews.getD ((s6.regs.rdx.toBitVec - x4.env.eb).toNat / 8) 0#64) &&& 65536#32 == 0#32) =
        false),
  ∀ (hce :
      BitVec.setWidth 64 (BitVec.setWidth 32 (x4.env.ews.getD ((s6.regs.rax.toBitVec - x4.env.eb).toNat / 8) 0#64)) =
        BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)),
  ∀ (hpe :
      BitVec.setWidth 64
          (BitVec.setWidth 32 (x4.env.ews.getD ((s6.regs.rax.toBitVec + 8#64 - x4.env.eb).toNat / 8) 0#64)) =
        s5.regs.rax.toBitVec),
  ∀ (heta :
      capsF2.eta = true),
  ∀ (hceq :
      tbl.ctor = c),
  ∀ (hpeq :
      targs.length = tbl.numParams),
  ∀ (hfail :
      cvF2.lps ≠ cvT.lps → structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = Except.ok (false, σ4)),
  ∀ (hv1' :
      σ4.store.viewE? hh1 = some (NodeE.const c us)),
  ∀ (hdnc :
      (σ4.store.decodeN c).isSome = true),
  ∀ (hdlus :
      (σ4.store.decodeLs us).isSome = true),
  ∀ (lus :
      List Handle),
  ∀ (hvlus :
      σ4.store.viewLs? us = some lus),
  ∀ (hwus :
      @Eq (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
        (u64At (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).us
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) us
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) (@List.length Handle lus))),
  ∀ (hus32 :
      @LT.lt Nat instLTNat us
        (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
          (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))),
  ∀ (hlus33 :
      lus.length < 2 ^ 33),
  ∀ (hus2 :
      @LE.le Nat instLENat
        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) us (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (@List.length (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
          (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).us)),
  ∀ (haa4 :
      Red.appArgsAccS σ4.store x.a.a [] = some aargs),
  ∀ (hn14 :
      Red.numArgsS σ4.store x.a.a 0 = some na),
  ∀ (hla4 :
      LiveE σ4.store x.a.a),
  ∀ (hlb4 :
      LiveE σ4.store x.a.b),
  ∀ (halen :
      aargs.length = na),
  ∀ (hpLlt :
      Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32 + 1 ≤ x4.env.ews.length),
  ∀ (hpClt :
      Store.fld (ws.getD (o + 1) 0#64) 32 32 + 1 ≤ ws.length),
  ∀ (hcntT :
      u32At x4.env.ews (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0 = cvT.lps.length),
  ∀ (hcntC :
      u32At ws (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0 = cvF2.lps.length),
  ∀ (hcT :
      Store.fld (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64) 0 32 = cvT.lps.length),
  ∀ (hcC :
      Store.fld (ws.getD (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64) 0 32 = cvF2.lps.length),
  ∀ (husv :
      (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us'),
  ∀ (hr12v :
      (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us),
  ∀ (hpLv :
      (BitVec.setWidth 64 (BitVec.setWidth 32 (x4.env.ews.getD (oT' + 1) 0#64 >>> (8 * 4)))).toNat =
        Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32),
  ∀ (hpCv :
      (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> (8 * 4)))).toNat =
        Store.fld (ws.getD (o + 1) 0#64) 32 32),
  ∀ (hnfv :
      (BitVec.setWidth 64 (BitVec.setWidth 32 (x4.env.ews.getD pT 0#64 >>> (8 * 4)))).toNat =
        Store.fld (x4.env.ews.getD pT 0#64) 32 32),
  ∀ (hdxN' :
      s2.regs.rdx.toBitVec = base),
  ∀ (hgT :
      x4.env.eb.toNat + 8 * Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32 < 2 ^ 64),
  ∀ (hgC :
      base.toNat + 8 * Store.fld (ws.getD (o + 1) 0#64) 32 32 < 2 ^ 64),
  ∀ (hA :
      (BitVec.setWidth 64
            (BitVec.setWidth 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64))).toNat =
        cvT.lps.length),
  ∀ (hB2 :
      (u64At x4.img.us (us' + 2)).toNat = lus'.length),
  ∀ (hnp32 :
      np < 2 ^ 32),
  ∀ (hnf32 :
      nf < 2 ^ 32),
  ∀ (hwtbv :
      (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = wtb),
  ∀ (hrcxN :
      s6.regs.rcx.toBitVec = x4.env.eb),
  ∀ (hrdT :
      RdOK
        (s6.regs.rcx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64)
        4),
  ∀ (hrdC :
      RdOK
        (s2.regs.rdx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                  (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
            8#64)
        4),
  ∀ (hrdW :
      RdOK
        (s.regs.r15.toBitVec + BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) * 4#64 + 8#64)
        8),
  ∀ (hrdW' :
      RdOK
        (s.regs.r15.toBitVec + 8#64 + BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) * 4#64)
        8),
  ∀ (hrdS :
      RdOK (s.regs.rsp.toBitVec - 104#64 + 64#64) 8),
  ∀ (hslotA :
      s.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec - 104#64 + 64#64),
  ∀ (hslotE :
      BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 us'),
  ∀ (hrsiE :
      s6.regs.rcx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64 =
        x4.env.eb + BitVec.ofNat 64 (8 * Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32)),
  ∀ (hr13E :
      s2.regs.rdx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                  (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
            8#64 =
        base + BitVec.ofNat 64 (8 * Store.fld (ws.getD (o + 1) 0#64) 32 32)),
  ∀ (hsame :
      ws = x4.env.ews →
        Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32 = Store.fld (ws.getD (o + 1) 0#64) 32 32 → cvT.lps = cvF2.lps),
  @wpS r_entry_g4_i0
    (@List.cons Directive
      (@Kraken.Directive.instr Instr ConstExpr
        (Instr.regular Width.W64 Width.W32
          (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32))
            (@Operand.regOrMem Width.W32
              (@RegOrMem.mem Width.W32
                (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.rsi)) (@none AddrIndex)
                  ↑(@OfNat.ofNat Int64 (nat_lit 0) (@Int64.instOfNat (nat_lit 0)))))))))
      (@List.cons Directive
        (@Kraken.Directive.instr Instr ConstExpr
          (Instr.regular Width.W64 Width.W64
            (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64))
              (@Operand.regOrMem Width.W64
                (@RegOrMem.mem Width.W64
                  (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.rbp)) (@none AddrIndex)
                    ↑(@OfNat.ofNat Int64 (nat_lit 64) (@Int64.instOfNat (nat_lit 64)))))))))
        (@List.cons Directive
          (@Kraken.Directive.instr Instr ConstExpr
            (Instr.regular Width.W64 Width.W64
              (@Operation.cmp Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))
                (@Operand.regOrMem Width.W64
                  (@RegOrMem.mem Width.W64
                    (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.r15))
                      (@some AddrIndex (AddrIndex.mk Reg64.rdi Width.W32))
                      ↑(@OfNat.ofNat Int64 (nat_lit 8) (@Int64.instOfNat (nat_lit 8)))))))))
          (@List.cons Directive
            (@Kraken.Directive.instr Instr ConstExpr
              (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz "struct_eta_full__false")))
            (@List.cons Directive
              (@Kraken.Directive.instr Instr ConstExpr
                (Instr.regular Width.W64 Width.W32
                  (@Operation.cmp Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32))
                    (@Operand.regOrMem Width.W32
                      (@RegOrMem.mem Width.W32
                        (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.r13)) (@none AddrIndex)
                          ↑(@OfNat.ofNat Int64 (nat_lit 0) (@Int64.instOfNat (nat_lit 0)))))))))
              (@List.cons Directive
                (@Kraken.Directive.instr Instr ConstExpr
                  (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz "struct_eta_full__false")))
                (@List.nil Directive)))))))
    (fun s' =>
      @Runs r_entry_g4_i0
        (@Host.addrOf (@XHost.toHost r_entry_g4_i0)
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@List.length Directive b0)))
        s'
        (@Cuts.Tgt r_entry_g4_i0 (Cut (@KView.withEnv r_entry_g4_i0 W)) (@cuts r_entry_g4_i0 W K n x R ra t)
          (@Contract.Outcome (KArgs (@KView.withEnv r_entry_g4_i0 W) HHD)
            (@structEtaFullC (@KView.withEnv r_entry_g4_i0 W) r_entry_g4_i0 K n)
            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x R ra t)
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))))
    (fun a s' =>
      @Runs r_entry_g4_i0 a s'
        (@Cuts.Tgt r_entry_g4_i0 (Cut (@KView.withEnv r_entry_g4_i0 W)) (@cuts r_entry_g4_i0 W K n x R ra t)
          (@Contract.Outcome (KArgs (@KView.withEnv r_entry_g4_i0 W) HHD)
            (@structEtaFullC (@KView.withEnv r_entry_g4_i0 W) r_entry_g4_i0 K n)
            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x R ra t)
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))))
    (MachineData.mk
      (Reg64s.mk s6.regs.rax
        (UInt64.ofBitVec
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) s.regs.rdi.toBitVec)))
        s6.regs.rcx s6.regs.rdx
        (UInt64.ofBitVec
          (@HAdd.hAdd Width.W64.type Width.W64.type Width.W64.type
            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rcx.toBitVec
            (@HMul.hMul Width.W64.type (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              Width.W64.type (@instHMul Width.W64.type (@BitVec.instMul Width.W64.bits))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                  (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).ews
                      (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd Width.W64.type
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                              (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rdx.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                      (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd Width.W64.type
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                              (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rdx.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
        s6.regs.rdi
        (UInt64.ofBitVec
          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s.regs.rsp.toBitVec
            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
        (UInt64.ofBitVec
          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s.regs.rsp.toBitVec
            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
        s6.regs.r8 s6.regs.r9 s6.regs.r10 s6.regs.r11
        (UInt64.ofBitVec
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
              (@KImg.img (@KView.withEnv r_entry_g4_i0 W) (@KArgs.x (@KView.withEnv r_entry_g4_i0 W) HHD x)).us
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) s1.regs.rdx.toBitVec)
                (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
        (UInt64.ofBitVec
          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s2.regs.rdx.toBitVec
            (@HMul.hMul (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@instHMul (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (@BitVec.instMul (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                  (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) ws
                      (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s2.regs.rax.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            base))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                      (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s2.regs.rax.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            base))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
        s.regs.r14 s.regs.r15)
      s6.zmms
      (@Flags.sub Width.W64
        (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).ews
              (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                    (@HAdd.hAdd Width.W64.type (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      Width.W64.type (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                    (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).eb))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
        s5.regs.rax.toBitVec)
      false s6.dmem)
    ((pointsTo64
            (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
              s.regs.rsp.toBitVec
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))))
            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).ews
                    (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                      (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          (@HAdd.hAdd Width.W64.type
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                          (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).eb))
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                    (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                      (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          (@HAdd.hAdd Width.W64.type
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                          (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).eb))
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))).sepConj
        ((((Heap.pointsToWords32 s.regs.r15.toBitVec (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).us).sepConj
                  ((pointsTo64
                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.r14.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 72) (instOfNatNat (nat_lit 72)))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).top)).sepConj
                    ((pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).limit)).sepConj <| (pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 88) (instOfNatNat (nat_lit 88)))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).limit (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))).sepConj <|
                      ((HotCellsApp2 s.regs.r14.toBitVec (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).tapp).sepConj
                        ((HotCellsLam2 s.regs.r14.toBitVec
                              (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).tlam).sepConj
                          (HotCellsPi2 s.regs.r14.toBitVec
                            (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).tpi)))))).sepConj
              (((@KView.withEnv r_entry_g4_i0 W).T.cells s.regs.r14.toBitVec
                    (@KImg.tv (@KView.withEnv r_entry_g4_i0 W) x4)).sepConj
                (((pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 1248) (instOfNatNat (nat_lit 1248)))))
                          (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).eb).sepConj
                      ((pointsTo64
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s.regs.r14.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 1256) (instOfNatNat (nat_lit 1256)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).eb
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                  (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).et)))).sepConj
                        ((pointsTo64
                              (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                s.regs.r14.toBitVec
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@OfNat.ofNat Nat (nat_lit 1264) (instOfNatNat (nat_lit 1264)))))
                              (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).eb
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                    (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                    (@List.length (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).ews))))).sepConj
                          ((pointsTo64
                                (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                  s.regs.r14.toBitVec
                                  (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@OfNat.ofNat Nat (nat_lit 536) (instOfNatNat (nat_lit 536)))))
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).n)).sepConj
                            ((pointsTo64
                                  (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    s.regs.r14.toBitVec
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 544) (instOfNatNat (nat_lit 544)))))
                                  (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).rb
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                        (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).rt)))).sepConj
                              ((pointsTo64
                                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                      s.regs.r14.toBitVec
                                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                        (@OfNat.ofNat Nat (nat_lit 1392) (instOfNatNat (nat_lit 1392)))))
                                    (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).rb).sepConj
                                ((pointsTo64
                                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                        s.regs.r14.toBitVec
                                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                          (@OfNat.ofNat Nat (nat_lit 1400) (instOfNatNat (nat_lit 1400)))))
                                      (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).ob).sepConj
                                  ((pointsTo64
                                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@instHAdd
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@BitVec.instAdd
                                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                          s.regs.r14.toBitVec
                                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                            (@OfNat.ofNat Nat (nat_lit 1448) (instOfNatNat (nat_lit 1448)))))
                                        (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).mb).sepConj
                                    ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).eb
                                          (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).ews).sepConj
                                      ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).ob
                                            (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).ows).sepConj
                                        ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).mb
                                              (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).mws).sepConj
                                          (pointsToWords64 (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).rb
                                            (@KImg.env (@KView.withEnv r_entry_g4_i0 W) x4).rws)))))))))))).sepConj
                  ((Store.pointsToWords32
                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.r14.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 8192) (instOfNatNat (nat_lit 8192)))))
                        (@KImg.hs (@KView.withEnv r_entry_g4_i0 W) x4)).sepConj
                    ((@KView.withEnv r_entry_g4_i0 W).keptCells s.regs.r14.toBitVec s.regs.r15.toBitVec
                      (@KImg.kept (@KView.withEnv r_entry_g4_i0 W) x4)))))).sepConj
          (((pointsTo64
                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.r14.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))))
                    (@KArgs.lim (@KView.withEnv r_entry_g4_i0 W) HHD x)).sepConj
                ((pointsTo64
                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.r14.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) φ4)).sepConj
                  (pointsTo64
                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.r14.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 1240) (instOfNatNat (nat_lit 1240)))))
                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@KArgs.e (@KView.withEnv r_entry_g4_i0 W) HHD x).toNat)))).sepConj
            ((memRegion (@KArgs.lo (@KView.withEnv r_entry_g4_i0 W) HHD x)
                  (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat)
                    (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.rsp.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
                    (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@KArgs.lo (@KView.withEnv r_entry_g4_i0 W) HHD x)))).sepConj
              ((pointsTo64
                    (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.rsp.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 72) (instOfNatNat (nat_lit 72)))))
                    (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                      (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                        (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).us
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            s5.regs.rdx.toBitVec)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                ((pointsTo64
                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.rsp.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))
                      (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                        (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                          (@KImg.img (@KView.withEnv r_entry_g4_i0 W) x4).us
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              s5.regs.rdx.toBitVec)
                            (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                  ((pointsTo64
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.rsp.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s5.regs.rax.toBitVec).sepConj
                    ((pointsTo64
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.rsp.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 48) (instOfNatNat (nat_lit 48)))))
                          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                              s4.regs.rax.toBitVec))).sepConj
                      ((pointsTo64
                            (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s.regs.rsp.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))
                            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                                (@KImg.img (@KView.withEnv r_entry_g4_i0 W)
                                    (@KArgs.x (@KView.withEnv r_entry_g4_i0 W) HHD x)).us
                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                  (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    s1.regs.rdx.toBitVec)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                        ((pointsTo64
                              (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                s.regs.rsp.toBitVec
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@OfNat.ofNat Nat (nat_lit 88) (instOfNatNat (nat_lit 88)))))
                              s1.regs.rax.toBitVec).sepConj
                          ((pointsTo64
                                (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                  s.regs.rsp.toBitVec
                                  (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@OfNat.ofNat Nat (nat_lit 96) (instOfNatNat (nat_lit 96)))))
                                s.regs.rdx.toBitVec).sepConj
                            ((pointsTo64
                                  (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    s.regs.rsp.toBitVec
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104)))))
                                  (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                    (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                      s.regs.rsi.toBitVec))).sepConj
                              ((pointsTo64
                                    (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                      s.regs.rsp.toBitVec
                                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                        (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
                                    s.regs.r13.toBitVec).sepConj
                                ((pointsTo64
                                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                        s.regs.rsp.toBitVec
                                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                          (@OfNat.ofNat Nat (nat_lit 24) (instOfNatNat (nat_lit 24)))))
                                      s.regs.r12.toBitVec).sepConj
                                  ((pointsTo64
                                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@instHSub
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@BitVec.instSub
                                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                          s.regs.rsp.toBitVec
                                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                            (@OfNat.ofNat Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))))
                                        s.regs.rbp.toBitVec).sepConj
                                    ((pointsTo64
                                          (@HSub.hSub
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@instHSub
                                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                              (@BitVec.instSub
                                                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                            s.regs.rsp.toBitVec
                                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                              (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                                          s.regs.rbx.toBitVec).sepConj
                                      ((pointsTo64 s.regs.rsp.toBitVec ra.toBitVec).sepConj R))))))))))))))))).Satisfies

set_option linter.unusedVariables false in
def r_entry_T1 : Prop :=
  ∀ [r_entry_t1_i0 :
      XHost],
  ∀ (W :
      KView),
  ∀ (K :
      EnvV → Nat → Bool → KnotH),
  ∀ {k :
      Nat},
  ∀ (hk :
      XInfixAt code k),
  ∀ (n :
      Nat),
  ∀ (x :
      KArgs W.withEnv HHD),
  ∀ (R :
      SepProp),
  ∀ (ra :
      Int64),
  ∀ (t :
      MachineData),
  ∀ (s :
      MachineData),
  ∀ (m :
      DataMem),
  ∀ (hkept :
      Kept t s),
  ∀ (hal :
      s.regs.rsp.toBitVec.toNat % 16 = 8),
  ∀ (h14 :
      s.regs.r14.toBitVec = x.S),
  ∀ (h15 :
      s.regs.r15.toBitVec = x.B),
  ∀ (hdi :
      s.regs.rdi.toBitVec.toNat = x.a.a),
  ∀ (hsi :
      s.regs.rsi.toBitVec.toNat = x.a.b),
  ∀ (hdx :
      s.regs.rdx.toBitVec.toNat = x.a.d),
  ∀ (hφn :
      x.φ ≤ n),
  ∀ (hφt :
      x.φ ≤ fuelTop),
  ∀ (hlim :
      x.lo.toNat + cStackSlack ≤ x.lim.toNat),
  ∀ (hacc :
      KAcc W.withEnv x.S x.B x.x),
  ∀ (ha32 :
      x.a.a < 2 ^ 32),
  ∀ (hb32 :
      x.a.b < 2 ^ 32),
  ∀ (hspb :
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec),
  ∀ (hbxr :
      s.regs.rbx = t.regs.rbx),
  ∀ (hbpr :
      s.regs.rbp = t.regs.rbp),
  ∀ (h12r :
      s.regs.r12 = t.regs.r12),
  ∀ (h13r :
      s.regs.r13 = t.regs.r13),
  ∀ (h14r :
      s.regs.r14 = t.regs.r14),
  ∀ (h15r :
      s.regs.r15 = t.regs.r15),
  ∀ (h14t :
      t.regs.r14.toBitVec = x.S),
  ∀ (h15t :
      t.regs.r15.toBitVec = x.B),
  ∀ (hget :
      x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat),
  ∀ (hareat :
      StackArea x.lo t.regs.rsp.toBitVec),
  ∀ (s1 :
      MachineData),
  ∀ (na :
      Nat),
  ∀ (hh1 :
      Nat),
  ∀ (hrax1 :
      (afterCall
                  {
                    regs :=
                      { rax := s.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s.regs.rcx, rdx := s.regs.rdx,
                        rsi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                        rdi := s.regs.rdi, rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s.regs.r8, r9 := s.regs.r9,
                        r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
                    zmms := s.zmms, status := Flags.sub (s.regs.rsp.toBitVec - 32#64) 72#64, df := s.df, dmem := s.dmem }
                  s1).regs.rax.toBitVec.toNat =
        na),
  ∀ (hax1' :
      s1.regs.rax.toBitVec.toNat = na),
  ∀ (c :
      Handle),
  ∀ (us :
      Handle),
  ∀ (vc :
      NodeN),
  ∀ (s2 :
      MachineData),
  ∀ (φ2 :
      Nat),
  ∀ (base :
      BitVec 64),
  ∀ (ws :
      List (BitVec 64)),
  ∀ (lim :
      Nat),
  ∀ (o :
      Nat),
  ∀ (Oth :
      SepProp),
  ∀ (cvF2 :
      CValH),
  ∀ (np :
      Nat),
  ∀ (nf :
      Nat),
  ∀ (T0 :
      Handle),
  ∀ (hnp :
      Store.fld (ws.getD (o + 3) 0) 0 32 = np),
  ∀ (hnf :
      Store.fld (ws.getD (o + 3) 0) 32 32 = nf),
  ∀ (hna' :
      na = np + nf),
  ∀ (aargs :
      List Handle),
  ∀ (s3 :
      MachineData),
  ∀ (tb :
      Handle),
  ∀ (σ3 :
      RState),
  ∀ (x3 :
      KImg W.withEnv),
  ∀ (φ3 :
      Nat),
  ∀ (s4 :
      MachineData),
  ∀ (wtb :
      Handle),
  ∀ (σ4 :
      RState),
  ∀ (x4 :
      KImg W.withEnv),
  ∀ (φ4 :
      Nat),
  ∀ (hrep4 :
      KRep W.withEnv (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).fe x4 σ4),
  ∀ (hlwtb :
      LiveE σ4.store wtb),
  ∀ (henv4 :
      x4.env = x.x.env),
  ∀ (hgeo34 :
      KGeom W.withEnv x.x x4),
  ∀ (hext34 :
      x.σ.store.Ext σ4.store),
  ∀ (hφ42 :
      φ4 ≤ x.φ),
  ∀ (hext34_pk :
      ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ4.store x.x.img x4.img),
  ∀ (hgo :
      structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
        StructEtaFull.W x.e (K x.fe n x.e) x.fe x.a.d x.a.b c cvF2 us aargs wtb σ4),
  ∀ (s5 :
      MachineData),
  ∀ (kt :
      Nat),
  ∀ (hw5 :
      Nat),
  ∀ (hn5 :
      Red.numArgsS σ4.store wtb 0 = some kt),
  ∀ (hfn5 :
      Red.appFnS σ4.store wtb = some hw5),
  ∀ (hax5' :
      s5.regs.rax.toBitVec.toNat = kt),
  ∀ (T :
      Handle),
  ∀ (us' :
      Handle),
  ∀ (hvw :
      σ4.store.viewE? hw5 = some (NodeE.const T us')),
  ∀ (vT :
      NodeN),
  ∀ (hrT :
      (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = T),
  ∀ (s6 :
      MachineData),
  ∀ (tbl :
      ProjTableH),
  ∀ (hft :
      EnvV.findTableV σ4.store x.fe T = some tbl),
  ∀ (pT :
      Nat),
  ∀ (cT :
      CInfoH),
  ∀ (oT' :
      Nat),
  ∀ (hetl :
      x4.env.et ≤ x4.env.ews.length),
  ∀ (cvT :
      CValH),
  ∀ (capsF2 :
      IndCapsH),
  ∀ (hfT :
      EnvV.findV σ4.store x.fe T = some (CInfoH.indInfo cvT capsF2)),
  ∀ (iA4 :
      (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat / 8 = pT),
  ∀ (mA4 :
      (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat % 8 = 4),
  ∀ (hnpT :
      tbl.numParams = Store.fld (x4.env.ews.getD (pT + 1) 0#64) 0 32),
  ∀ (hnfT :
      tbl.numFields = Store.fld (x4.env.ews.getD pT 0#64) 32 32),
  ∀ (targs :
      List Handle),
  ∀ (hta :
      Red.appArgsAccS σ4.store wtb [] = some targs),
  ∀ (htlen :
      targs.length = kt),
  ∀ (lus' :
      List Handle),
  ∀ (hus'32 :
      us' < 2 ^ 32),
  ∀ (hus'2 :
      us' + 4 ≤ x4.img.us.length),
  ∀ (hlsn :
      σ4.store.lsLen? us' = some lus'.length),
  ∀ (hltT :
      ListAt x4.env.ews x4.env.et (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) cvT.lps),
  ∀ (heta :
      capsF2.eta = true),
  ∀ (hceq :
      tbl.ctor = c),
  ∀ (hpeq :
      targs.length = tbl.numParams),
  ∀ (hfail :
      cvF2.lps ≠ cvT.lps → structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = Except.ok (false, σ4)),
  ∀ (hdlus :
      (σ4.store.decodeLs us).isSome = true),
  ∀ (lus :
      List Handle),
  ∀ (hus32 :
      @LT.lt Nat instLTNat us
        (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
          (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))),
  ∀ (haa4 :
      Red.appArgsAccS σ4.store x.a.a [] = some aargs),
  ∀ (hn14 :
      Red.numArgsS σ4.store x.a.a 0 = some na),
  ∀ (hla4 :
      LiveE σ4.store x.a.a),
  ∀ (hlb4 :
      LiveE σ4.store x.a.b),
  ∀ (halen :
      aargs.length = na),
  ∀ (hcntT :
      u32At x4.env.ews (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0 = cvT.lps.length),
  ∀ (hcT :
      Store.fld (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64) 0 32 = cvT.lps.length),
  ∀ (hcC :
      Store.fld (ws.getD (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64) 0 32 = cvF2.lps.length),
  ∀ (husv :
      (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us'),
  ∀ (hr12v :
      (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us),
  ∀ (hA :
      (BitVec.setWidth 64
            (BitVec.setWidth 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64))).toNat =
        cvT.lps.length),
  ∀ (hB2 :
      (u64At x4.img.us (us' + 2)).toNat = lus'.length),
  ∀ (hnp32 :
      np < 2 ^ 32),
  ∀ (hnf32 :
      nf < 2 ^ 32),
  ∀ (hwtbv :
      (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = wtb),
  ∀ (hrdT :
      RdOK
        (s6.regs.rcx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64)
        4),
  ∀ (hrdW :
      RdOK
        (s.regs.r15.toBitVec + BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) * 4#64 + 8#64)
        8),
  ∀ (hslotA :
      s.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec - 104#64 + 64#64),
  ∀ (hslotE :
      BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 us'),
  ∀ (hrsiE :
      s6.regs.rcx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64 =
        x4.env.eb + BitVec.ofNat 64 (8 * Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32)),
  ∀ (hcTv :
      (BitVec.extractLsb' 0 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64)).toNat =
        cvT.lps.length),
  ∀ (hcCv :
      (BitVec.extractLsb' 0 32 (ws.getD (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64)).toNat = cvF2.lps.length),
  ∀ (hcT64 :
      (BitVec.setWidth 64
            (BitVec.extractLsb' 0 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64))).toNat =
        cvT.lps.length),
  ∀ (hcCv' :
      (BitVec.extractLsb' 0 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32) 0#64)).toNat =
        cvF2.lps.length),
  ∀ (hr13E' :
      s2.regs.rdx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s2.regs.rax.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s2.regs.rax.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64 =
        x4.env.eb + BitVec.ofNat 64 (8 * Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32)),
  ∀ (hrdS' :
      RdOK (s.regs.rsp.toBitVec - 40#64) 8),
  ∀ (hlcC'' :
      ListAt x4.env.ews x4.env.et (Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32) cvF2.lps),
  ∀ (hlps :
      cvT.lps = cvF2.lps),
  ∀ (hrsiE2 :
      s6.regs.rcx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64 =
        x4.env.eb + BitVec.ofNat 64 (8 * Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32)),
  @wpS r_entry_t1_i0
    (@List.cons Directive
      (@Kraken.Directive.instr Instr ConstExpr
        (Instr.regular Width.W64 Width.W32
          (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32))
            (@Operand.regOrMem Width.W32
              (@RegOrMem.mem Width.W32
                (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.rsi)) (@none AddrIndex)
                  ↑(@OfNat.ofNat Int64 (nat_lit 0) (@Int64.instOfNat (nat_lit 0)))))))))
      (@List.cons Directive
        (@Kraken.Directive.instr Instr ConstExpr
          (Instr.regular Width.W64 Width.W64
            (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64))
              (@Operand.regOrMem Width.W64
                (@RegOrMem.mem Width.W64
                  (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.rbp)) (@none AddrIndex)
                    ↑(@OfNat.ofNat Int64 (nat_lit 64) (@Int64.instOfNat (nat_lit 64)))))))))
        (@List.cons Directive
          (@Kraken.Directive.instr Instr ConstExpr
            (Instr.regular Width.W64 Width.W64
              (@Operation.cmp Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))
                (@Operand.regOrMem Width.W64
                  (@RegOrMem.mem Width.W64
                    (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.r15))
                      (@some AddrIndex (AddrIndex.mk Reg64.rdi Width.W32))
                      ↑(@OfNat.ofNat Int64 (nat_lit 8) (@Int64.instOfNat (nat_lit 8)))))))))
          (@List.cons Directive
            (@Kraken.Directive.instr Instr ConstExpr
              (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz "struct_eta_full__false")))
            (@List.cons Directive
              (@Kraken.Directive.instr Instr ConstExpr
                (Instr.regular Width.W64 Width.W32
                  (@Operation.cmp Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32))
                    (@Operand.regOrMem Width.W32
                      (@RegOrMem.mem Width.W32
                        (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.r13)) (@none AddrIndex)
                          ↑(@OfNat.ofNat Int64 (nat_lit 0) (@Int64.instOfNat (nat_lit 0)))))))))
              (@List.cons Directive
                (@Kraken.Directive.instr Instr ConstExpr
                  (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz "struct_eta_full__false")))
                (@List.nil Directive)))))))
    (fun s' =>
      @Runs r_entry_t1_i0
        (@Host.addrOf (@XHost.toHost r_entry_t1_i0)
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@List.length Directive b0)))
        s'
        (@Cuts.Tgt r_entry_t1_i0 (Cut (@KView.withEnv r_entry_t1_i0 W)) (@cuts r_entry_t1_i0 W K n x R ra t)
          (@Contract.Outcome (KArgs (@KView.withEnv r_entry_t1_i0 W) HHD)
            (@structEtaFullC (@KView.withEnv r_entry_t1_i0 W) r_entry_t1_i0 K n)
            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x R ra t)
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))))
    (fun a s' =>
      @Runs r_entry_t1_i0 a s'
        (@Cuts.Tgt r_entry_t1_i0 (Cut (@KView.withEnv r_entry_t1_i0 W)) (@cuts r_entry_t1_i0 W K n x R ra t)
          (@Contract.Outcome (KArgs (@KView.withEnv r_entry_t1_i0 W) HHD)
            (@structEtaFullC (@KView.withEnv r_entry_t1_i0 W) r_entry_t1_i0 K n)
            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x R ra t)
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))))
    (MachineData.mk
      (Reg64s.mk s6.regs.rax
        (UInt64.ofBitVec
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) s.regs.rdi.toBitVec)))
        s6.regs.rcx s6.regs.rdx
        (UInt64.ofBitVec
          (@HAdd.hAdd Width.W64.type Width.W64.type Width.W64.type
            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rcx.toBitVec
            (@HMul.hMul Width.W64.type (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              Width.W64.type (@instHMul Width.W64.type (@BitVec.instMul Width.W64.bits))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                  (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).ews
                      (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd Width.W64.type
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                              (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rdx.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                      (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd Width.W64.type
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                              (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rdx.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
        s6.regs.rdi
        (UInt64.ofBitVec
          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s.regs.rsp.toBitVec
            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
        (UInt64.ofBitVec
          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s.regs.rsp.toBitVec
            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
        s6.regs.r8 s6.regs.r9 s6.regs.r10 s6.regs.r11
        (UInt64.ofBitVec
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
              (@KImg.img (@KView.withEnv r_entry_t1_i0 W) (@KArgs.x (@KView.withEnv r_entry_t1_i0 W) HHD x)).us
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) s1.regs.rdx.toBitVec)
                (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
        (UInt64.ofBitVec
          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s2.regs.rdx.toBitVec
            (@HMul.hMul (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@instHMul (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (@BitVec.instMul (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                  (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).ews
                      (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s2.regs.rax.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                      (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s2.regs.rax.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
        s.regs.r14 s.regs.r15)
      s6.zmms
      (@Flags.sub Width.W64
        (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).ews
              (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                    (@HAdd.hAdd Width.W64.type (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      Width.W64.type (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                    (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
        s5.regs.rax.toBitVec)
      false s6.dmem)
    ((pointsTo64
            (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
              s.regs.rsp.toBitVec
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))))
            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).ews
                    (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                      (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          (@HAdd.hAdd Width.W64.type
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                          (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb))
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                    (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                      (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          (@HAdd.hAdd Width.W64.type
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                          (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb))
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))).sepConj
        ((((Heap.pointsToWords32 s.regs.r15.toBitVec (@KImg.img (@KView.withEnv r_entry_t1_i0 W) x4).us).sepConj
                  ((pointsTo64
                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.r14.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 72) (instOfNatNat (nat_lit 72)))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@KImg.img (@KView.withEnv r_entry_t1_i0 W) x4).top)).sepConj
                    ((pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@KImg.img (@KView.withEnv r_entry_t1_i0 W) x4).limit)).sepConj <| (pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 88) (instOfNatNat (nat_lit 88)))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@KImg.img (@KView.withEnv r_entry_t1_i0 W) x4).limit (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))).sepConj <|
                      ((HotCellsApp2 s.regs.r14.toBitVec (@KImg.img (@KView.withEnv r_entry_t1_i0 W) x4).tapp).sepConj
                        ((HotCellsLam2 s.regs.r14.toBitVec
                              (@KImg.img (@KView.withEnv r_entry_t1_i0 W) x4).tlam).sepConj
                          (HotCellsPi2 s.regs.r14.toBitVec
                            (@KImg.img (@KView.withEnv r_entry_t1_i0 W) x4).tpi)))))).sepConj
              (((@KView.withEnv r_entry_t1_i0 W).T.cells s.regs.r14.toBitVec
                    (@KImg.tv (@KView.withEnv r_entry_t1_i0 W) x4)).sepConj
                (((pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 1248) (instOfNatNat (nat_lit 1248)))))
                          (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb).sepConj
                      ((pointsTo64
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s.regs.r14.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 1256) (instOfNatNat (nat_lit 1256)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                  (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).et)))).sepConj
                        ((pointsTo64
                              (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                s.regs.r14.toBitVec
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@OfNat.ofNat Nat (nat_lit 1264) (instOfNatNat (nat_lit 1264)))))
                              (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                    (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                    (@List.length (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).ews))))).sepConj
                          ((pointsTo64
                                (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                  s.regs.r14.toBitVec
                                  (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@OfNat.ofNat Nat (nat_lit 536) (instOfNatNat (nat_lit 536)))))
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).n)).sepConj
                            ((pointsTo64
                                  (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    s.regs.r14.toBitVec
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 544) (instOfNatNat (nat_lit 544)))))
                                  (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).rb
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                        (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).rt)))).sepConj
                              ((pointsTo64
                                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                      s.regs.r14.toBitVec
                                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                        (@OfNat.ofNat Nat (nat_lit 1392) (instOfNatNat (nat_lit 1392)))))
                                    (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).rb).sepConj
                                ((pointsTo64
                                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                        s.regs.r14.toBitVec
                                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                          (@OfNat.ofNat Nat (nat_lit 1400) (instOfNatNat (nat_lit 1400)))))
                                      (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).ob).sepConj
                                  ((pointsTo64
                                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@instHAdd
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@BitVec.instAdd
                                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                          s.regs.r14.toBitVec
                                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                            (@OfNat.ofNat Nat (nat_lit 1448) (instOfNatNat (nat_lit 1448)))))
                                        (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).mb).sepConj
                                    ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).eb
                                          (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).ews).sepConj
                                      ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).ob
                                            (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).ows).sepConj
                                        ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).mb
                                              (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).mws).sepConj
                                          (pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).rb
                                            (@KImg.env (@KView.withEnv r_entry_t1_i0 W) x4).rws)))))))))))).sepConj
                  ((Store.pointsToWords32
                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.r14.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 8192) (instOfNatNat (nat_lit 8192)))))
                        (@KImg.hs (@KView.withEnv r_entry_t1_i0 W) x4)).sepConj
                    ((@KView.withEnv r_entry_t1_i0 W).keptCells s.regs.r14.toBitVec s.regs.r15.toBitVec
                      (@KImg.kept (@KView.withEnv r_entry_t1_i0 W) x4)))))).sepConj
          (((pointsTo64
                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.r14.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))))
                    (@KArgs.lim (@KView.withEnv r_entry_t1_i0 W) HHD x)).sepConj
                ((pointsTo64
                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.r14.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) φ4)).sepConj
                  (pointsTo64
                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.r14.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 1240) (instOfNatNat (nat_lit 1240)))))
                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@KArgs.e (@KView.withEnv r_entry_t1_i0 W) HHD x).toNat)))).sepConj
            ((memRegion (@KArgs.lo (@KView.withEnv r_entry_t1_i0 W) HHD x)
                  (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat)
                    (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.rsp.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
                    (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@KArgs.lo (@KView.withEnv r_entry_t1_i0 W) HHD x)))).sepConj
              ((pointsTo64
                    (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.rsp.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 72) (instOfNatNat (nat_lit 72)))))
                    (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                      (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                        (@KImg.img (@KView.withEnv r_entry_t1_i0 W) x4).us
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            s5.regs.rdx.toBitVec)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                ((pointsTo64
                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.rsp.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))
                      (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                        (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                          (@KImg.img (@KView.withEnv r_entry_t1_i0 W) x4).us
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              s5.regs.rdx.toBitVec)
                            (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                  ((pointsTo64
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.rsp.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s5.regs.rax.toBitVec).sepConj
                    ((pointsTo64
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.rsp.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 48) (instOfNatNat (nat_lit 48)))))
                          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                              s4.regs.rax.toBitVec))).sepConj
                      ((pointsTo64
                            (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s.regs.rsp.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))
                            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                                (@KImg.img (@KView.withEnv r_entry_t1_i0 W)
                                    (@KArgs.x (@KView.withEnv r_entry_t1_i0 W) HHD x)).us
                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                  (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    s1.regs.rdx.toBitVec)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                        ((pointsTo64
                              (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                s.regs.rsp.toBitVec
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@OfNat.ofNat Nat (nat_lit 88) (instOfNatNat (nat_lit 88)))))
                              s1.regs.rax.toBitVec).sepConj
                          ((pointsTo64
                                (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                  s.regs.rsp.toBitVec
                                  (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@OfNat.ofNat Nat (nat_lit 96) (instOfNatNat (nat_lit 96)))))
                                s.regs.rdx.toBitVec).sepConj
                            ((pointsTo64
                                  (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    s.regs.rsp.toBitVec
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104)))))
                                  (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                    (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                      s.regs.rsi.toBitVec))).sepConj
                              ((pointsTo64
                                    (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                      s.regs.rsp.toBitVec
                                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                        (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
                                    s.regs.r13.toBitVec).sepConj
                                ((pointsTo64
                                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                        s.regs.rsp.toBitVec
                                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                          (@OfNat.ofNat Nat (nat_lit 24) (instOfNatNat (nat_lit 24)))))
                                      s.regs.r12.toBitVec).sepConj
                                  ((pointsTo64
                                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@instHSub
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@BitVec.instSub
                                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                          s.regs.rsp.toBitVec
                                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                            (@OfNat.ofNat Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))))
                                        s.regs.rbp.toBitVec).sepConj
                                    ((pointsTo64
                                          (@HSub.hSub
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@instHSub
                                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                              (@BitVec.instSub
                                                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                            s.regs.rsp.toBitVec
                                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                              (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                                          s.regs.rbx.toBitVec).sepConj
                                      ((pointsTo64 s.regs.rsp.toBitVec ra.toBitVec).sepConj R))))))))))))))))).Satisfies

set_option linter.unusedVariables false in
/-- The same at the second call. -/
def r_entry_T2 : Prop :=
  ∀ [r_entry_t2_i0 :
      XHost],
  ∀ (W :
      KView),
  ∀ (K :
      EnvV → Nat → Bool → KnotH),
  ∀ {k :
      Nat},
  ∀ (hk :
      XInfixAt code k),
  ∀ (n :
      Nat),
  ∀ (x :
      KArgs W.withEnv HHD),
  ∀ (R :
      SepProp),
  ∀ (ra :
      Int64),
  ∀ (t :
      MachineData),
  ∀ (s :
      MachineData),
  ∀ (m :
      DataMem),
  ∀ (hkept :
      Kept t s),
  ∀ (hal :
      s.regs.rsp.toBitVec.toNat % 16 = 8),
  ∀ (h14 :
      s.regs.r14.toBitVec = x.S),
  ∀ (h15 :
      s.regs.r15.toBitVec = x.B),
  ∀ (hdi :
      s.regs.rdi.toBitVec.toNat = x.a.a),
  ∀ (hsi :
      s.regs.rsi.toBitVec.toNat = x.a.b),
  ∀ (hdx :
      s.regs.rdx.toBitVec.toNat = x.a.d),
  ∀ (hφn :
      x.φ ≤ n),
  ∀ (hφt :
      x.φ ≤ fuelTop),
  ∀ (hlim :
      x.lo.toNat + cStackSlack ≤ x.lim.toNat),
  ∀ (hacc :
      KAcc W.withEnv x.S x.B x.x),
  ∀ (ha32 :
      x.a.a < 2 ^ 32),
  ∀ (hb32 :
      x.a.b < 2 ^ 32),
  ∀ (hspb :
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec),
  ∀ (hbxr :
      s.regs.rbx = t.regs.rbx),
  ∀ (hbpr :
      s.regs.rbp = t.regs.rbp),
  ∀ (h12r :
      s.regs.r12 = t.regs.r12),
  ∀ (h13r :
      s.regs.r13 = t.regs.r13),
  ∀ (h14r :
      s.regs.r14 = t.regs.r14),
  ∀ (h15r :
      s.regs.r15 = t.regs.r15),
  ∀ (h14t :
      t.regs.r14.toBitVec = x.S),
  ∀ (h15t :
      t.regs.r15.toBitVec = x.B),
  ∀ (hget :
      x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat),
  ∀ (hareat :
      StackArea x.lo t.regs.rsp.toBitVec),
  ∀ (s1 :
      MachineData),
  ∀ (na :
      Nat),
  ∀ (hh1 :
      Nat),
  ∀ (hrax1 :
      (afterCall
                  {
                    regs :=
                      { rax := s.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s.regs.rcx, rdx := s.regs.rdx,
                        rsi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                        rdi := s.regs.rdi, rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s.regs.r8, r9 := s.regs.r9,
                        r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
                    zmms := s.zmms, status := Flags.sub (s.regs.rsp.toBitVec - 32#64) 72#64, df := s.df, dmem := s.dmem }
                  s1).regs.rax.toBitVec.toNat =
        na),
  ∀ (hax1' :
      s1.regs.rax.toBitVec.toNat = na),
  ∀ (c :
      Handle),
  ∀ (us :
      Handle),
  ∀ (vc :
      NodeN),
  ∀ (s2 :
      MachineData),
  ∀ (φ2 :
      Nat),
  ∀ (base :
      BitVec 64),
  ∀ (ws :
      List (BitVec 64)),
  ∀ (lim :
      Nat),
  ∀ (o :
      Nat),
  ∀ (Oth :
      SepProp),
  ∀ (cvF2 :
      CValH),
  ∀ (np :
      Nat),
  ∀ (nf :
      Nat),
  ∀ (T0 :
      Handle),
  ∀ (hnp :
      Store.fld (ws.getD (o + 3) 0) 0 32 = np),
  ∀ (hnf :
      Store.fld (ws.getD (o + 3) 0) 32 32 = nf),
  ∀ (hna' :
      na = np + nf),
  ∀ (aargs :
      List Handle),
  ∀ (s3 :
      MachineData),
  ∀ (tb :
      Handle),
  ∀ (σ3 :
      RState),
  ∀ (x3 :
      KImg W.withEnv),
  ∀ (φ3 :
      Nat),
  ∀ (s4 :
      MachineData),
  ∀ (wtb :
      Handle),
  ∀ (σ4 :
      RState),
  ∀ (x4 :
      KImg W.withEnv),
  ∀ (φ4 :
      Nat),
  ∀ (hrep4 :
      KRep W.withEnv (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).fe x4 σ4),
  ∀ (hlwtb :
      LiveE σ4.store wtb),
  ∀ (henv4 :
      x4.env = x.x.env),
  ∀ (hgeo34 :
      KGeom W.withEnv x.x x4),
  ∀ (hext34 :
      x.σ.store.Ext σ4.store),
  ∀ (hφ42 :
      φ4 ≤ x.φ),
  ∀ (hext34_pk :
      ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ4.store x.x.img x4.img),
  ∀ (hgo :
      structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
        StructEtaFull.W x.e (K x.fe n x.e) x.fe x.a.d x.a.b c cvF2 us aargs wtb σ4),
  ∀ (s5 :
      MachineData),
  ∀ (kt :
      Nat),
  ∀ (hw5 :
      Nat),
  ∀ (hn5 :
      Red.numArgsS σ4.store wtb 0 = some kt),
  ∀ (hfn5 :
      Red.appFnS σ4.store wtb = some hw5),
  ∀ (hax5' :
      s5.regs.rax.toBitVec.toNat = kt),
  ∀ (T :
      Handle),
  ∀ (us' :
      Handle),
  ∀ (hvw :
      σ4.store.viewE? hw5 = some (NodeE.const T us')),
  ∀ (vT :
      NodeN),
  ∀ (hrT :
      (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = T),
  ∀ (s6 :
      MachineData),
  ∀ (tbl :
      ProjTableH),
  ∀ (hft :
      EnvV.findTableV σ4.store x.fe T = some tbl),
  ∀ (pT :
      Nat),
  ∀ (cT :
      CInfoH),
  ∀ (oT' :
      Nat),
  ∀ (hetl :
      x4.env.et ≤ x4.env.ews.length),
  ∀ (cvT :
      CValH),
  ∀ (capsF2 :
      IndCapsH),
  ∀ (hfT :
      EnvV.findV σ4.store x.fe T = some (CInfoH.indInfo cvT capsF2)),
  ∀ (iA4 :
      (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat / 8 = pT),
  ∀ (mA4 :
      (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat % 8 = 4),
  ∀ (hnpT :
      tbl.numParams = Store.fld (x4.env.ews.getD (pT + 1) 0#64) 0 32),
  ∀ (hnfT :
      tbl.numFields = Store.fld (x4.env.ews.getD pT 0#64) 32 32),
  ∀ (targs :
      List Handle),
  ∀ (hta :
      Red.appArgsAccS σ4.store wtb [] = some targs),
  ∀ (htlen :
      targs.length = kt),
  ∀ (lus' :
      List Handle),
  ∀ (hus'32 :
      us' < 2 ^ 32),
  ∀ (hus'2 :
      us' + 4 ≤ x4.img.us.length),
  ∀ (hlsn :
      σ4.store.lsLen? us' = some lus'.length),
  ∀ (hltT :
      ListAt x4.env.ews x4.env.et (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) cvT.lps),
  ∀ (heta :
      capsF2.eta = true),
  ∀ (hceq :
      tbl.ctor = c),
  ∀ (hpeq :
      targs.length = tbl.numParams),
  ∀ (hfail :
      cvF2.lps ≠ cvT.lps → structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = Except.ok (false, σ4)),
  ∀ (hdlus :
      (σ4.store.decodeLs us).isSome = true),
  ∀ (lus :
      List Handle),
  ∀ (hus32 :
      @LT.lt Nat instLTNat us
        (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
          (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))),
  ∀ (haa4 :
      Red.appArgsAccS σ4.store x.a.a [] = some aargs),
  ∀ (hn14 :
      Red.numArgsS σ4.store x.a.a 0 = some na),
  ∀ (hla4 :
      LiveE σ4.store x.a.a),
  ∀ (hlb4 :
      LiveE σ4.store x.a.b),
  ∀ (halen :
      aargs.length = na),
  ∀ (hcntT :
      u32At x4.env.ews (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0 = cvT.lps.length),
  ∀ (hcT :
      Store.fld (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64) 0 32 = cvT.lps.length),
  ∀ (hcC :
      Store.fld (ws.getD (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64) 0 32 = cvF2.lps.length),
  ∀ (husv :
      (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us'),
  ∀ (hr12v :
      (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us),
  ∀ (hA :
      (BitVec.setWidth 64
            (BitVec.setWidth 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64))).toNat =
        cvT.lps.length),
  ∀ (hB2 :
      (u64At x4.img.us (us' + 2)).toNat = lus'.length),
  ∀ (hnp32 :
      np < 2 ^ 32),
  ∀ (hnf32 :
      nf < 2 ^ 32),
  ∀ (hwtbv :
      (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = wtb),
  ∀ (hrdT :
      RdOK
        (s6.regs.rcx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64)
        4),
  ∀ (hrdW :
      RdOK
        (s.regs.r15.toBitVec + BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) * 4#64 + 8#64)
        8),
  ∀ (hslotA :
      s.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec - 104#64 + 64#64),
  ∀ (hslotE :
      BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 us'),
  ∀ (hrsiE :
      s6.regs.rcx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64 =
        x4.env.eb + BitVec.ofNat 64 (8 * Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32)),
  ∀ (hcTv :
      (BitVec.extractLsb' 0 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64)).toNat =
        cvT.lps.length),
  ∀ (hcCv :
      (BitVec.extractLsb' 0 32 (ws.getD (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64)).toNat = cvF2.lps.length),
  ∀ (hcT64 :
      (BitVec.setWidth 64
            (BitVec.extractLsb' 0 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64))).toNat =
        cvT.lps.length),
  ∀ (hlcC' :
      ListAt x4.env.ews lim (Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32) cvF2.lps),
  ∀ (hlimC' :
      lim ≤ x4.env.ews.length),
  ∀ (hcCv' :
      (BitVec.extractLsb' 0 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32) 0#64)).toNat =
        cvF2.lps.length),
  ∀ (hr13E' :
      s2.regs.rdx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s2.regs.rax.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s2.regs.rax.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64 =
        x4.env.eb + BitVec.ofNat 64 (8 * Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32)),
  ∀ (hrdS' :
      RdOK (s.regs.rsp.toBitVec - 40#64) 8),
  ∀ (hrdC' :
      RdOK
        (s2.regs.rdx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s2.regs.rax.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s2.regs.rax.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64)
        4),
  ∀ (hlcC'' :
      ListAt x4.env.ews x4.env.et (Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32) cvF2.lps),
  ∀ (hne :
      ¬Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32 = Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32),
  @wpS r_entry_t2_i0
    (@List.cons Directive
      (@Kraken.Directive.instr Instr ConstExpr
        (Instr.regular Width.W64 Width.W32
          (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32))
            (@Operand.regOrMem Width.W32
              (@RegOrMem.mem Width.W32
                (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.rsi)) (@none AddrIndex)
                  ↑(@OfNat.ofNat Int64 (nat_lit 0) (@Int64.instOfNat (nat_lit 0)))))))))
      (@List.cons Directive
        (@Kraken.Directive.instr Instr ConstExpr
          (Instr.regular Width.W64 Width.W64
            (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64))
              (@Operand.regOrMem Width.W64
                (@RegOrMem.mem Width.W64
                  (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.rbp)) (@none AddrIndex)
                    ↑(@OfNat.ofNat Int64 (nat_lit 64) (@Int64.instOfNat (nat_lit 64)))))))))
        (@List.cons Directive
          (@Kraken.Directive.instr Instr ConstExpr
            (Instr.regular Width.W64 Width.W64
              (@Operation.cmp Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))
                (@Operand.regOrMem Width.W64
                  (@RegOrMem.mem Width.W64
                    (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.r15))
                      (@some AddrIndex (AddrIndex.mk Reg64.rdi Width.W32))
                      ↑(@OfNat.ofNat Int64 (nat_lit 8) (@Int64.instOfNat (nat_lit 8)))))))))
          (@List.cons Directive
            (@Kraken.Directive.instr Instr ConstExpr
              (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz "struct_eta_full__false")))
            (@List.cons Directive
              (@Kraken.Directive.instr Instr ConstExpr
                (Instr.regular Width.W64 Width.W32
                  (@Operation.cmp Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32))
                    (@Operand.regOrMem Width.W32
                      (@RegOrMem.mem Width.W32
                        (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.r13)) (@none AddrIndex)
                          ↑(@OfNat.ofNat Int64 (nat_lit 0) (@Int64.instOfNat (nat_lit 0)))))))))
              (@List.cons Directive
                (@Kraken.Directive.instr Instr ConstExpr
                  (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz "struct_eta_full__false")))
                (@List.nil Directive)))))))
    (fun s' =>
      @Runs r_entry_t2_i0
        (@Host.addrOf (@XHost.toHost r_entry_t2_i0)
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@List.length Directive b0)))
        s'
        (@Cuts.Tgt r_entry_t2_i0 (Cut (@KView.withEnv r_entry_t2_i0 W)) (@cuts r_entry_t2_i0 W K n x R ra t)
          (@Contract.Outcome (KArgs (@KView.withEnv r_entry_t2_i0 W) HHD)
            (@structEtaFullC (@KView.withEnv r_entry_t2_i0 W) r_entry_t2_i0 K n)
            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x R ra t)
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))))
    (fun a s' =>
      @Runs r_entry_t2_i0 a s'
        (@Cuts.Tgt r_entry_t2_i0 (Cut (@KView.withEnv r_entry_t2_i0 W)) (@cuts r_entry_t2_i0 W K n x R ra t)
          (@Contract.Outcome (KArgs (@KView.withEnv r_entry_t2_i0 W) HHD)
            (@structEtaFullC (@KView.withEnv r_entry_t2_i0 W) r_entry_t2_i0 K n)
            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x R ra t)
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))))
    (MachineData.mk
      (Reg64s.mk s6.regs.rax
        (UInt64.ofBitVec
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) s.regs.rdi.toBitVec)))
        s6.regs.rcx s6.regs.rdx
        (UInt64.ofBitVec
          (@HAdd.hAdd Width.W64.type Width.W64.type Width.W64.type
            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rcx.toBitVec
            (@HMul.hMul Width.W64.type (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              Width.W64.type (@instHMul Width.W64.type (@BitVec.instMul Width.W64.bits))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                  (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).ews
                      (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd Width.W64.type
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                              (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rdx.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                      (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd Width.W64.type
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                              (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rdx.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
        s6.regs.rdi
        (UInt64.ofBitVec
          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s.regs.rsp.toBitVec
            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
        (UInt64.ofBitVec
          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s.regs.rsp.toBitVec
            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
        s6.regs.r8 s6.regs.r9 s6.regs.r10 s6.regs.r11
        (UInt64.ofBitVec
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
              (@KImg.img (@KView.withEnv r_entry_t2_i0 W) (@KArgs.x (@KView.withEnv r_entry_t2_i0 W) HHD x)).us
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) s1.regs.rdx.toBitVec)
                (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
        (UInt64.ofBitVec
          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s2.regs.rdx.toBitVec
            (@HMul.hMul (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@instHMul (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (@BitVec.instMul (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                  (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).ews
                      (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s2.regs.rax.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                      (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s2.regs.rax.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
        s.regs.r14 s.regs.r15)
      s6.zmms
      (@Flags.sub Width.W64
        (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).ews
              (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                    (@HAdd.hAdd Width.W64.type (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      Width.W64.type (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                    (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
        s5.regs.rax.toBitVec)
      false s6.dmem)
    ((pointsTo64
            (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
              s.regs.rsp.toBitVec
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))))
            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).ews
                    (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                      (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          (@HAdd.hAdd Width.W64.type
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                          (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb))
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                    (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                      (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          (@HAdd.hAdd Width.W64.type
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                          (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb))
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))).sepConj
        ((((Heap.pointsToWords32 s.regs.r15.toBitVec (@KImg.img (@KView.withEnv r_entry_t2_i0 W) x4).us).sepConj
                  ((pointsTo64
                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.r14.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 72) (instOfNatNat (nat_lit 72)))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@KImg.img (@KView.withEnv r_entry_t2_i0 W) x4).top)).sepConj
                    ((pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@KImg.img (@KView.withEnv r_entry_t2_i0 W) x4).limit)).sepConj <| (pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 88) (instOfNatNat (nat_lit 88)))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@KImg.img (@KView.withEnv r_entry_t2_i0 W) x4).limit (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))).sepConj <|
                      ((HotCellsApp2 s.regs.r14.toBitVec (@KImg.img (@KView.withEnv r_entry_t2_i0 W) x4).tapp).sepConj
                        ((HotCellsLam2 s.regs.r14.toBitVec
                              (@KImg.img (@KView.withEnv r_entry_t2_i0 W) x4).tlam).sepConj
                          (HotCellsPi2 s.regs.r14.toBitVec
                            (@KImg.img (@KView.withEnv r_entry_t2_i0 W) x4).tpi)))))).sepConj
              (((@KView.withEnv r_entry_t2_i0 W).T.cells s.regs.r14.toBitVec
                    (@KImg.tv (@KView.withEnv r_entry_t2_i0 W) x4)).sepConj
                (((pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 1248) (instOfNatNat (nat_lit 1248)))))
                          (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb).sepConj
                      ((pointsTo64
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s.regs.r14.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 1256) (instOfNatNat (nat_lit 1256)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                  (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).et)))).sepConj
                        ((pointsTo64
                              (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                s.regs.r14.toBitVec
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@OfNat.ofNat Nat (nat_lit 1264) (instOfNatNat (nat_lit 1264)))))
                              (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                    (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                    (@List.length (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).ews))))).sepConj
                          ((pointsTo64
                                (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                  s.regs.r14.toBitVec
                                  (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@OfNat.ofNat Nat (nat_lit 536) (instOfNatNat (nat_lit 536)))))
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).n)).sepConj
                            ((pointsTo64
                                  (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    s.regs.r14.toBitVec
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 544) (instOfNatNat (nat_lit 544)))))
                                  (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).rb
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                        (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).rt)))).sepConj
                              ((pointsTo64
                                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                      s.regs.r14.toBitVec
                                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                        (@OfNat.ofNat Nat (nat_lit 1392) (instOfNatNat (nat_lit 1392)))))
                                    (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).rb).sepConj
                                ((pointsTo64
                                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                        s.regs.r14.toBitVec
                                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                          (@OfNat.ofNat Nat (nat_lit 1400) (instOfNatNat (nat_lit 1400)))))
                                      (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).ob).sepConj
                                  ((pointsTo64
                                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@instHAdd
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@BitVec.instAdd
                                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                          s.regs.r14.toBitVec
                                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                            (@OfNat.ofNat Nat (nat_lit 1448) (instOfNatNat (nat_lit 1448)))))
                                        (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).mb).sepConj
                                    ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).eb
                                          (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).ews).sepConj
                                      ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).ob
                                            (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).ows).sepConj
                                        ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).mb
                                              (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).mws).sepConj
                                          (pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).rb
                                            (@KImg.env (@KView.withEnv r_entry_t2_i0 W) x4).rws)))))))))))).sepConj
                  ((Store.pointsToWords32
                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.r14.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 8192) (instOfNatNat (nat_lit 8192)))))
                        (@KImg.hs (@KView.withEnv r_entry_t2_i0 W) x4)).sepConj
                    ((@KView.withEnv r_entry_t2_i0 W).keptCells s.regs.r14.toBitVec s.regs.r15.toBitVec
                      (@KImg.kept (@KView.withEnv r_entry_t2_i0 W) x4)))))).sepConj
          (((pointsTo64
                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.r14.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))))
                    (@KArgs.lim (@KView.withEnv r_entry_t2_i0 W) HHD x)).sepConj
                ((pointsTo64
                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.r14.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) φ4)).sepConj
                  (pointsTo64
                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.r14.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 1240) (instOfNatNat (nat_lit 1240)))))
                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@KArgs.e (@KView.withEnv r_entry_t2_i0 W) HHD x).toNat)))).sepConj
            ((memRegion (@KArgs.lo (@KView.withEnv r_entry_t2_i0 W) HHD x)
                  (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat)
                    (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.rsp.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
                    (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@KArgs.lo (@KView.withEnv r_entry_t2_i0 W) HHD x)))).sepConj
              ((pointsTo64
                    (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.rsp.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 72) (instOfNatNat (nat_lit 72)))))
                    (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                      (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                        (@KImg.img (@KView.withEnv r_entry_t2_i0 W) x4).us
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            s5.regs.rdx.toBitVec)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                ((pointsTo64
                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.rsp.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))
                      (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                        (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                          (@KImg.img (@KView.withEnv r_entry_t2_i0 W) x4).us
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              s5.regs.rdx.toBitVec)
                            (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                  ((pointsTo64
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.rsp.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s5.regs.rax.toBitVec).sepConj
                    ((pointsTo64
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.rsp.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 48) (instOfNatNat (nat_lit 48)))))
                          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                              s4.regs.rax.toBitVec))).sepConj
                      ((pointsTo64
                            (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s.regs.rsp.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))
                            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                                (@KImg.img (@KView.withEnv r_entry_t2_i0 W)
                                    (@KArgs.x (@KView.withEnv r_entry_t2_i0 W) HHD x)).us
                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                  (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    s1.regs.rdx.toBitVec)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                        ((pointsTo64
                              (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                s.regs.rsp.toBitVec
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@OfNat.ofNat Nat (nat_lit 88) (instOfNatNat (nat_lit 88)))))
                              s1.regs.rax.toBitVec).sepConj
                          ((pointsTo64
                                (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                  s.regs.rsp.toBitVec
                                  (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@OfNat.ofNat Nat (nat_lit 96) (instOfNatNat (nat_lit 96)))))
                                s.regs.rdx.toBitVec).sepConj
                            ((pointsTo64
                                  (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    s.regs.rsp.toBitVec
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104)))))
                                  (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                    (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                      s.regs.rsi.toBitVec))).sepConj
                              ((pointsTo64
                                    (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                      s.regs.rsp.toBitVec
                                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                        (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
                                    s.regs.r13.toBitVec).sepConj
                                ((pointsTo64
                                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                        s.regs.rsp.toBitVec
                                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                          (@OfNat.ofNat Nat (nat_lit 24) (instOfNatNat (nat_lit 24)))))
                                      s.regs.r12.toBitVec).sepConj
                                  ((pointsTo64
                                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@instHSub
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@BitVec.instSub
                                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                          s.regs.rsp.toBitVec
                                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                            (@OfNat.ofNat Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))))
                                        s.regs.rbp.toBitVec).sepConj
                                    ((pointsTo64
                                          (@HSub.hSub
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@instHSub
                                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                              (@BitVec.instSub
                                                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                            s.regs.rsp.toBitVec
                                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                              (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                                          s.regs.rbx.toBitVec).sepConj
                                      ((pointsTo64 s.regs.rsp.toBitVec ra.toBitVec).sepConj R))))))))))))))))).Satisfies

set_option linter.unusedVariables false in
/-- The same at the third call. -/
def r_entry_T3 : Prop :=
  ∀ [r_entry_t3_i0 :
      XHost],
  ∀ (W :
      KView),
  ∀ (K :
      EnvV → Nat → Bool → KnotH),
  ∀ {k :
      Nat},
  ∀ (hk :
      XInfixAt code k),
  ∀ (n :
      Nat),
  ∀ (x :
      KArgs W.withEnv HHD),
  ∀ (R :
      SepProp),
  ∀ (ra :
      Int64),
  ∀ (t :
      MachineData),
  ∀ (s :
      MachineData),
  ∀ (m :
      DataMem),
  ∀ (hkept :
      Kept t s),
  ∀ (hal :
      s.regs.rsp.toBitVec.toNat % 16 = 8),
  ∀ (h14 :
      s.regs.r14.toBitVec = x.S),
  ∀ (h15 :
      s.regs.r15.toBitVec = x.B),
  ∀ (hdi :
      s.regs.rdi.toBitVec.toNat = x.a.a),
  ∀ (hsi :
      s.regs.rsi.toBitVec.toNat = x.a.b),
  ∀ (hdx :
      s.regs.rdx.toBitVec.toNat = x.a.d),
  ∀ (hφn :
      x.φ ≤ n),
  ∀ (hφt :
      x.φ ≤ fuelTop),
  ∀ (hlim :
      x.lo.toNat + cStackSlack ≤ x.lim.toNat),
  ∀ (hacc :
      KAcc W.withEnv x.S x.B x.x),
  ∀ (ha32 :
      x.a.a < 2 ^ 32),
  ∀ (hb32 :
      x.a.b < 2 ^ 32),
  ∀ (hspb :
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec),
  ∀ (hbxr :
      s.regs.rbx = t.regs.rbx),
  ∀ (hbpr :
      s.regs.rbp = t.regs.rbp),
  ∀ (h12r :
      s.regs.r12 = t.regs.r12),
  ∀ (h13r :
      s.regs.r13 = t.regs.r13),
  ∀ (h14r :
      s.regs.r14 = t.regs.r14),
  ∀ (h15r :
      s.regs.r15 = t.regs.r15),
  ∀ (h14t :
      t.regs.r14.toBitVec = x.S),
  ∀ (h15t :
      t.regs.r15.toBitVec = x.B),
  ∀ (hget :
      x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat),
  ∀ (hareat :
      StackArea x.lo t.regs.rsp.toBitVec),
  ∀ (s1 :
      MachineData),
  ∀ (na :
      Nat),
  ∀ (hh1 :
      Nat),
  ∀ (hrax1 :
      (afterCall
                  {
                    regs :=
                      { rax := s.regs.rax,
                        rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) },
                        rcx := s.regs.rcx, rdx := s.regs.rdx,
                        rsi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
                        rdi := s.regs.rdi, rsp := { toBitVec := s.regs.rsp.toBitVec - 104#64 },
                        rbp := { toBitVec := s.regs.rsp.toBitVec - 104#64 }, r8 := s.regs.r8, r9 := s.regs.r9,
                        r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
                    zmms := s.zmms, status := Flags.sub (s.regs.rsp.toBitVec - 32#64) 72#64, df := s.df, dmem := s.dmem }
                  s1).regs.rax.toBitVec.toNat =
        na),
  ∀ (hax1' :
      s1.regs.rax.toBitVec.toNat = na),
  ∀ (c :
      Handle),
  ∀ (us :
      Handle),
  ∀ (vc :
      NodeN),
  ∀ (s2 :
      MachineData),
  ∀ (φ2 :
      Nat),
  ∀ (base :
      BitVec 64),
  ∀ (ws :
      List (BitVec 64)),
  ∀ (lim :
      Nat),
  ∀ (o :
      Nat),
  ∀ (Oth :
      SepProp),
  ∀ (hlim' :
      lim ≤ ws.length),
  ∀ (cvF2 :
      CValH),
  ∀ (np :
      Nat),
  ∀ (nf :
      Nat),
  ∀ (T0 :
      Handle),
  ∀ (hnp :
      Store.fld (ws.getD (o + 3) 0) 0 32 = np),
  ∀ (hnf :
      Store.fld (ws.getD (o + 3) 0) 32 32 = nf),
  ∀ (hna' :
      na = np + nf),
  ∀ (aargs :
      List Handle),
  ∀ (s3 :
      MachineData),
  ∀ (tb :
      Handle),
  ∀ (σ3 :
      RState),
  ∀ (x3 :
      KImg W.withEnv),
  ∀ (φ3 :
      Nat),
  ∀ (s4 :
      MachineData),
  ∀ (wtb :
      Handle),
  ∀ (σ4 :
      RState),
  ∀ (x4 :
      KImg W.withEnv),
  ∀ (φ4 :
      Nat),
  ∀ (hrep4 :
      KRep W.withEnv (KArgs.mk x.S x.B x.fe x3 σ3 φ3 x.e x.lo x.lim (HD.mk tb x.a.d)).fe x4 σ4),
  ∀ (hlwtb :
      LiveE σ4.store wtb),
  ∀ (henv4 :
      x4.env = x.x.env),
  ∀ (hgeo34 :
      KGeom W.withEnv x.x x4),
  ∀ (hext34 :
      x.σ.store.Ext σ4.store),
  ∀ (hφ42 :
      φ4 ≤ x.φ),
  ∀ (hext34_pk :
      ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ4.store x.x.img x4.img),
  ∀ (hgo :
      structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
        StructEtaFull.W x.e (K x.fe n x.e) x.fe x.a.d x.a.b c cvF2 us aargs wtb σ4),
  ∀ (s5 :
      MachineData),
  ∀ (kt :
      Nat),
  ∀ (hw5 :
      Nat),
  ∀ (hn5 :
      Red.numArgsS σ4.store wtb 0 = some kt),
  ∀ (hfn5 :
      Red.appFnS σ4.store wtb = some hw5),
  ∀ (hax5' :
      s5.regs.rax.toBitVec.toNat = kt),
  ∀ (T :
      Handle),
  ∀ (us' :
      Handle),
  ∀ (hvw :
      σ4.store.viewE? hw5 = some (NodeE.const T us')),
  ∀ (vT :
      NodeN),
  ∀ (hrT :
      (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = T),
  ∀ (s6 :
      MachineData),
  ∀ (tbl :
      ProjTableH),
  ∀ (hft :
      EnvV.findTableV σ4.store x.fe T = some tbl),
  ∀ (pT :
      Nat),
  ∀ (cT :
      CInfoH),
  ∀ (oT' :
      Nat),
  ∀ (hetl :
      x4.env.et ≤ x4.env.ews.length),
  ∀ (cvT :
      CValH),
  ∀ (capsF2 :
      IndCapsH),
  ∀ (hfT :
      EnvV.findV σ4.store x.fe T = some (CInfoH.indInfo cvT capsF2)),
  ∀ (iA4 :
      (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat / 8 = pT),
  ∀ (mA4 :
      (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat % 8 = 4),
  ∀ (hnpT :
      tbl.numParams = Store.fld (x4.env.ews.getD (pT + 1) 0#64) 0 32),
  ∀ (hnfT :
      tbl.numFields = Store.fld (x4.env.ews.getD pT 0#64) 32 32),
  ∀ (targs :
      List Handle),
  ∀ (hta :
      Red.appArgsAccS σ4.store wtb [] = some targs),
  ∀ (htlen :
      targs.length = kt),
  ∀ (lus' :
      List Handle),
  ∀ (hus'32 :
      us' < 2 ^ 32),
  ∀ (hus'2 :
      us' + 4 ≤ x4.img.us.length),
  ∀ (hlsn :
      σ4.store.lsLen? us' = some lus'.length),
  ∀ (hltT :
      ListAt x4.env.ews x4.env.et (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) cvT.lps),
  ∀ (hlcC :
      ListAt ws lim (Store.fld (ws.getD (o + 1) 0#64) 32 32) cvF2.lps),
  ∀ (heta :
      capsF2.eta = true),
  ∀ (hceq :
      tbl.ctor = c),
  ∀ (hpeq :
      targs.length = tbl.numParams),
  ∀ (hfail :
      cvF2.lps ≠ cvT.lps → structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = Except.ok (false, σ4)),
  ∀ (hdlus :
      (σ4.store.decodeLs us).isSome = true),
  ∀ (lus :
      List Handle),
  ∀ (hus32 :
      @LT.lt Nat instLTNat us
        (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
          (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))),
  ∀ (haa4 :
      Red.appArgsAccS σ4.store x.a.a [] = some aargs),
  ∀ (hn14 :
      Red.numArgsS σ4.store x.a.a 0 = some na),
  ∀ (hla4 :
      LiveE σ4.store x.a.a),
  ∀ (hlb4 :
      LiveE σ4.store x.a.b),
  ∀ (halen :
      aargs.length = na),
  ∀ (hcntC :
      u32At ws (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0 = cvF2.lps.length),
  ∀ (hcT :
      Store.fld (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64) 0 32 = cvT.lps.length),
  ∀ (hcC :
      Store.fld (ws.getD (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64) 0 32 = cvF2.lps.length),
  ∀ (husv :
      (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us'),
  ∀ (hr12v :
      (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us),
  ∀ (hA :
      (BitVec.setWidth 64
            (BitVec.setWidth 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64))).toNat =
        cvT.lps.length),
  ∀ (hB2 :
      (u64At x4.img.us (us' + 2)).toNat = lus'.length),
  ∀ (hnp32 :
      np < 2 ^ 32),
  ∀ (hnf32 :
      nf < 2 ^ 32),
  ∀ (hwtbv :
      (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = wtb),
  ∀ (hrdT :
      RdOK
        (s6.regs.rcx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64)
        4),
  ∀ (hrdC :
      RdOK
        (s2.regs.rdx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                  (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
            8#64)
        4),
  ∀ (hrdW :
      RdOK
        (s.regs.r15.toBitVec + BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) * 4#64 + 8#64)
        8),
  ∀ (hrdS :
      RdOK (s.regs.rsp.toBitVec - 104#64 + 64#64) 8),
  ∀ (hslotA :
      s.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec - 104#64 + 64#64),
  ∀ (hslotE :
      BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 us'),
  ∀ (hrsiE :
      s6.regs.rcx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
                  (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) *
            8#64 =
        x4.env.eb + BitVec.ofNat 64 (8 * Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32)),
  ∀ (hr13E :
      s2.regs.rdx.toBitVec +
          BitVec.setWidth 64
              (BitVec.setWidth 32
                (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
                  (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) *
            8#64 =
        base + BitVec.ofNat 64 (8 * Store.fld (ws.getD (o + 1) 0#64) 32 32)),
  ∀ (hcTv :
      (BitVec.extractLsb' 0 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64)).toNat =
        cvT.lps.length),
  ∀ (hcCv :
      (BitVec.extractLsb' 0 32 (ws.getD (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64)).toNat = cvF2.lps.length),
  ∀ (hcT64 :
      (BitVec.setWidth 64
            (BitVec.extractLsb' 0 32 (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64))).toNat =
        cvT.lps.length),
  ∀ (hbe :
      base = x.x.env.rb),
  ∀ (hwe :
      ws = x.x.env.rws),
  ∀ (hle :
      lim = x.x.env.rt),
  ∀ (hbC :
      base = x4.env.rb),
  ∀ (hwC :
      ws = x4.env.rws),
  @wpS r_entry_t3_i0
    (@List.cons Directive
      (@Kraken.Directive.instr Instr ConstExpr
        (Instr.regular Width.W64 Width.W32
          (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32))
            (@Operand.regOrMem Width.W32
              (@RegOrMem.mem Width.W32
                (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.rsi)) (@none AddrIndex)
                  ↑(@OfNat.ofNat Int64 (nat_lit 0) (@Int64.instOfNat (nat_lit 0)))))))))
      (@List.cons Directive
        (@Kraken.Directive.instr Instr ConstExpr
          (Instr.regular Width.W64 Width.W64
            (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64))
              (@Operand.regOrMem Width.W64
                (@RegOrMem.mem Width.W64
                  (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.rbp)) (@none AddrIndex)
                    ↑(@OfNat.ofNat Int64 (nat_lit 64) (@Int64.instOfNat (nat_lit 64)))))))))
        (@List.cons Directive
          (@Kraken.Directive.instr Instr ConstExpr
            (Instr.regular Width.W64 Width.W64
              (@Operation.cmp Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))
                (@Operand.regOrMem Width.W64
                  (@RegOrMem.mem Width.W64
                    (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.r15))
                      (@some AddrIndex (AddrIndex.mk Reg64.rdi Width.W32))
                      ↑(@OfNat.ofNat Int64 (nat_lit 8) (@Int64.instOfNat (nat_lit 8)))))))))
          (@List.cons Directive
            (@Kraken.Directive.instr Instr ConstExpr
              (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz "struct_eta_full__false")))
            (@List.cons Directive
              (@Kraken.Directive.instr Instr ConstExpr
                (Instr.regular Width.W64 Width.W32
                  (@Operation.cmp Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32))
                    (@Operand.regOrMem Width.W32
                      (@RegOrMem.mem Width.W32
                        (AddrExpr.mk (@some RegOrRip (RegOrRip.reg Reg64.r13)) (@none AddrIndex)
                          ↑(@OfNat.ofNat Int64 (nat_lit 0) (@Int64.instOfNat (nat_lit 0)))))))))
              (@List.cons Directive
                (@Kraken.Directive.instr Instr ConstExpr
                  (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz "struct_eta_full__false")))
                (@List.nil Directive)))))))
    (fun s' =>
      @Runs r_entry_t3_i0
        (@Host.addrOf (@XHost.toHost r_entry_t3_i0)
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@List.length Directive b0)))
        s'
        (@Cuts.Tgt r_entry_t3_i0 (Cut (@KView.withEnv r_entry_t3_i0 W)) (@cuts r_entry_t3_i0 W K n x R ra t)
          (@Contract.Outcome (KArgs (@KView.withEnv r_entry_t3_i0 W) HHD)
            (@structEtaFullC (@KView.withEnv r_entry_t3_i0 W) r_entry_t3_i0 K n)
            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x R ra t)
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))))
    (fun a s' =>
      @Runs r_entry_t3_i0 a s'
        (@Cuts.Tgt r_entry_t3_i0 (Cut (@KView.withEnv r_entry_t3_i0 W)) (@cuts r_entry_t3_i0 W K n x R ra t)
          (@Contract.Outcome (KArgs (@KView.withEnv r_entry_t3_i0 W) HHD)
            (@structEtaFullC (@KView.withEnv r_entry_t3_i0 W) r_entry_t3_i0 K n)
            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x R ra t)
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))))
    (MachineData.mk
      (Reg64s.mk s6.regs.rax
        (UInt64.ofBitVec
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) s.regs.rdi.toBitVec)))
        s6.regs.rcx s6.regs.rdx
        (UInt64.ofBitVec
          (@HAdd.hAdd Width.W64.type Width.W64.type Width.W64.type
            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rcx.toBitVec
            (@HMul.hMul Width.W64.type (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              Width.W64.type (@instHMul Width.W64.type (@BitVec.instMul Width.W64.bits))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                  (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).ews
                      (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd Width.W64.type
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                              (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rdx.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                      (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd Width.W64.type
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                              (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rdx.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).eb))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
        s6.regs.rdi
        (UInt64.ofBitVec
          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s.regs.rsp.toBitVec
            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
        (UInt64.ofBitVec
          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s.regs.rsp.toBitVec
            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
        s6.regs.r8 s6.regs.r9 s6.regs.r10 s6.regs.r11
        (UInt64.ofBitVec
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
              (@KImg.img (@KView.withEnv r_entry_t3_i0 W) (@KArgs.x (@KView.withEnv r_entry_t3_i0 W) HHD x)).us
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) s1.regs.rdx.toBitVec)
                (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
        (UInt64.ofBitVec
          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
            s2.regs.rdx.toBitVec
            (@HMul.hMul (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@instHMul (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (@BitVec.instMul (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                  (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) ws
                      (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s2.regs.rax.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            base))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                      (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                        (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s2.regs.rax.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                            base))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
        s.regs.r14 s.regs.r15)
      s6.zmms
      (@Flags.sub Width.W64
        (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
            (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
            (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).ews
              (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                    (@HAdd.hAdd Width.W64.type (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      Width.W64.type (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                    (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).eb))
                (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
        s5.regs.rax.toBitVec)
      false s6.dmem)
    ((pointsTo64
            (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
              s.regs.rsp.toBitVec
              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))))
            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                (@HShiftRight.hShiftRight (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@BitVec.instHShiftRightNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).ews
                    (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv)
                      (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          (@HAdd.hAdd Width.W64.type
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                          (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).eb))
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                    (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                      (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          (@HAdd.hAdd Width.W64.type
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Width.W64.type
                            (@instHAdd Width.W64.type (@BitVec.instAdd Width.W64.bits)) s6.regs.rax.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                          (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).eb))
                      (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))))).sepConj
        ((((Heap.pointsToWords32 s.regs.r15.toBitVec (@KImg.img (@KView.withEnv r_entry_t3_i0 W) x4).us).sepConj
                  ((pointsTo64
                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.r14.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 72) (instOfNatNat (nat_lit 72)))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@KImg.img (@KView.withEnv r_entry_t3_i0 W) x4).top)).sepConj
                    ((pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@KImg.img (@KView.withEnv r_entry_t3_i0 W) x4).limit)).sepConj <| (pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 88) (instOfNatNat (nat_lit 88)))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@KImg.img (@KView.withEnv r_entry_t3_i0 W) x4).limit (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))).sepConj <|
                      ((HotCellsApp2 s.regs.r14.toBitVec (@KImg.img (@KView.withEnv r_entry_t3_i0 W) x4).tapp).sepConj
                        ((HotCellsLam2 s.regs.r14.toBitVec
                              (@KImg.img (@KView.withEnv r_entry_t3_i0 W) x4).tlam).sepConj
                          (HotCellsPi2 s.regs.r14.toBitVec
                            (@KImg.img (@KView.withEnv r_entry_t3_i0 W) x4).tpi)))))).sepConj
              (((@KView.withEnv r_entry_t3_i0 W).T.cells s.regs.r14.toBitVec
                    (@KImg.tv (@KView.withEnv r_entry_t3_i0 W) x4)).sepConj
                (((pointsTo64
                          (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.r14.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 1248) (instOfNatNat (nat_lit 1248)))))
                          (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).eb).sepConj
                      ((pointsTo64
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s.regs.r14.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 1256) (instOfNatNat (nat_lit 1256)))))
                            (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).eb
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                  (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).et)))).sepConj
                        ((pointsTo64
                              (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                s.regs.r14.toBitVec
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@OfNat.ofNat Nat (nat_lit 1264) (instOfNatNat (nat_lit 1264)))))
                              (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).eb
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                    (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                    (@List.length (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).ews))))).sepConj
                          ((pointsTo64
                                (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                  s.regs.r14.toBitVec
                                  (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@OfNat.ofNat Nat (nat_lit 536) (instOfNatNat (nat_lit 536)))))
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).n)).sepConj
                            ((pointsTo64
                                  (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    s.regs.r14.toBitVec
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 544) (instOfNatNat (nat_lit 544)))))
                                  (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    base
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                        (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                        (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).rt)))).sepConj
                              ((pointsTo64
                                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                      s.regs.r14.toBitVec
                                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                        (@OfNat.ofNat Nat (nat_lit 1392) (instOfNatNat (nat_lit 1392)))))
                                    base).sepConj
                                ((pointsTo64
                                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                        s.regs.r14.toBitVec
                                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                          (@OfNat.ofNat Nat (nat_lit 1400) (instOfNatNat (nat_lit 1400)))))
                                      (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).ob).sepConj
                                  ((pointsTo64
                                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@instHAdd
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@BitVec.instAdd
                                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                          s.regs.r14.toBitVec
                                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                            (@OfNat.ofNat Nat (nat_lit 1448) (instOfNatNat (nat_lit 1448)))))
                                        (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).mb).sepConj
                                    ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).eb
                                          (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).ews).sepConj
                                      ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).ob
                                            (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).ows).sepConj
                                        ((pointsToWords64 (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).mb
                                              (@KImg.env (@KView.withEnv r_entry_t3_i0 W) x4).mws).sepConj
                                          (pointsToWords64 base ws)))))))))))).sepConj
                  ((Store.pointsToWords32
                        (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.r14.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 8192) (instOfNatNat (nat_lit 8192)))))
                        (@KImg.hs (@KView.withEnv r_entry_t3_i0 W) x4)).sepConj
                    ((@KView.withEnv r_entry_t3_i0 W).keptCells s.regs.r14.toBitVec s.regs.r15.toBitVec
                      (@KImg.kept (@KView.withEnv r_entry_t3_i0 W) x4)))))).sepConj
          (((pointsTo64
                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.r14.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))))
                    (@KArgs.lim (@KView.withEnv r_entry_t3_i0 W) HHD x)).sepConj
                ((pointsTo64
                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.r14.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) φ4)).sepConj
                  (pointsTo64
                    (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.r14.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 1240) (instOfNatNat (nat_lit 1240)))))
                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@KArgs.e (@KView.withEnv r_entry_t3_i0 W) HHD x).toNat)))).sepConj
            ((memRegion (@KArgs.lo (@KView.withEnv r_entry_t3_i0 W) HHD x)
                  (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat)
                    (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s.regs.rsp.toBitVec
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104))))))
                    (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@KArgs.lo (@KView.withEnv r_entry_t3_i0 W) HHD x)))).sepConj
              ((pointsTo64
                    (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      s.regs.rsp.toBitVec
                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat Nat (nat_lit 72) (instOfNatNat (nat_lit 72)))))
                    (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                      (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                        (@KImg.img (@KView.withEnv r_entry_t3_i0 W) x4).us
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            s5.regs.rdx.toBitVec)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                ((pointsTo64
                      (@HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.rsp.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104)))))
                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                      (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                        (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                          (@KImg.img (@KView.withEnv r_entry_t3_i0 W) x4).us
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              s5.regs.rdx.toBitVec)
                            (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                  ((pointsTo64
                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          s.regs.rsp.toBitVec
                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                        s5.regs.rax.toBitVec).sepConj
                    ((pointsTo64
                          (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                            s.regs.rsp.toBitVec
                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 48) (instOfNatNat (nat_lit 48)))))
                          (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                            (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                              s4.regs.rax.toBitVec))).sepConj
                      ((pointsTo64
                            (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                              s.regs.rsp.toBitVec
                              (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))
                            (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@List.getD (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                                (@KImg.img (@KView.withEnv r_entry_t3_i0 W)
                                    (@KArgs.x (@KView.withEnv r_entry_t3_i0 W) HHD x)).us
                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                  (@BitVec.toNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    s1.regs.rdx.toBitVec)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))).sepConj
                        ((pointsTo64
                              (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                s.regs.rsp.toBitVec
                                (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                  (@OfNat.ofNat Nat (nat_lit 88) (instOfNatNat (nat_lit 88)))))
                              s1.regs.rax.toBitVec).sepConj
                          ((pointsTo64
                                (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                  (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                  s.regs.rsp.toBitVec
                                  (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@OfNat.ofNat Nat (nat_lit 96) (instOfNatNat (nat_lit 96)))))
                                s.regs.rdx.toBitVec).sepConj
                            ((pointsTo64
                                  (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                    s.regs.rsp.toBitVec
                                    (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 104) (instOfNatNat (nat_lit 104)))))
                                  (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                    (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    (@BitVec.setWidth (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                      (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
                                      s.regs.rsi.toBitVec))).sepConj
                              ((pointsTo64
                                    (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                      (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                      s.regs.rsp.toBitVec
                                      (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                        (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
                                    s.regs.r13.toBitVec).sepConj
                                ((pointsTo64
                                      (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                        (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                        s.regs.rsp.toBitVec
                                        (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                          (@OfNat.ofNat Nat (nat_lit 24) (instOfNatNat (nat_lit 24)))))
                                      s.regs.r12.toBitVec).sepConj
                                  ((pointsTo64
                                        (@HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                          (@instHSub
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@BitVec.instSub
                                              (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                          s.regs.rsp.toBitVec
                                          (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                            (@OfNat.ofNat Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))))
                                        s.regs.rbp.toBitVec).sepConj
                                    ((pointsTo64
                                          (@HSub.hSub
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                            (@instHSub
                                              (BitVec (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                                              (@BitVec.instSub
                                                (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                                            s.regs.rsp.toBitVec
                                            (BitVec.ofNat (@OfNat.ofNat Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                              (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                                          s.regs.rbx.toBitVec).sepConj
                                      ((pointsTo64 s.regs.rsp.toBitVec ra.toBitVec).sepConj R))))))))))))))))).Satisfies

end ConLecheX86.F2.Prove.F7.StructEtaFull

/-! Axiom guards. -/
