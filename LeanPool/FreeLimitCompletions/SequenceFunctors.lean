/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.StageInduction

/-!
# Lifting of transformations and functors along basic sequences

Let `A` be a stage of a basic sequence with base `b`, and let `s` be a basic sequence of categories
over `R`. A transformation between functors from `A` to `R`, whose components on the base are lifted
to the last category of `s`, is lifted to an extension of `s`. A `D`-functor `A ⥤ R`, whose values
on the base are lifted, is lifted to an extension of `s`. Both proofs are inductions on the stages.

## Main results

* `Seq.ext_trans`: the lifting of transformations;
* `IsBicolimitD.exists_glue`: a `D`-functor on a 2-colimit is defined by `D`-functors on the terms
  and transformations which are coherent on the base;
* `Seq.ext_functor`: the lifting of functors.
-/

@[expose] public section

universe t u v u₁ w'

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

section Over

variable {D : ShapeClass.{v, t}} {I : Type v} {A : Type u₁} [Category.{v} A] {b : I → A}
  {R : Type u} [Category.{v} R] {Y Z : Slice R} (m : Y ⟶ Z) {T T' : A ⥤ Y.cat}

/-- A transformation over `R` between functors with values in `Y`, seen from `Z`. -/
def Slice.push (τ : T ⋙ Y.fn ⟶ T' ⋙ Y.fn) :
    (T ⋙ Slice.func m) ⋙ Z.fn ⟶ (T' ⋙ Slice.func m) ⋙ Z.fn where
  app a := m.iso.hom.app (T.obj a) ≫ τ.app a ≫ m.iso.inv.app (T'.obj a)
  naturality a a' f := by
    have h₁ : Z.fn.map ((Slice.func m).map (T.map f)) ≫ m.iso.hom.app (T.obj a') =
      m.iso.hom.app (T.obj a) ≫ Y.fn.map (T.map f) := m.iso.hom.naturality (T.map f)
    have h₂ : Y.fn.map (T'.map f) ≫ m.iso.inv.app (T'.obj a') =
      m.iso.inv.app (T'.obj a) ≫ Z.fn.map ((Slice.func m).map (T'.map f)) :=
        m.iso.inv.naturality (T'.map f)
    have h₃ : Y.fn.map (T.map f) ≫ τ.app a' = τ.app a ≫ Y.fn.map (T'.map f) := τ.naturality f
    change Z.fn.map ((Slice.func m).map (T.map f)) ≫ _ =
      _ ≫ Z.fn.map ((Slice.func m).map (T'.map f))
    rw [reassoc_of% h₁, reassoc_of% h₃, h₂]
    simp only [Category.assoc]

theorem Slice.map_eq_push {τ : T ⋙ Y.fn ⟶ T' ⋙ Y.fn} {a : A} {σ : T.obj a ⟶ T'.obj a}
    (h : Y.fn.map σ = τ.app a) :
    Z.fn.map ((Slice.func m).map σ) = (Slice.push m τ).app a :=
  (Slice.map_func m σ).trans (by rw [h]; rfl)

/-- **A transformation which is over `R` on the base is over `R`.** -/
theorem Slice.push_eq (hb : DGenerates D b) (hZ : IsDFunctor D Z.fn)
    (hT : IsDFunctor D (T ⋙ Slice.func m)) (hT' : IsDFunctor D (T' ⋙ Slice.func m))
    {τ : T ⋙ Y.fn ⟶ T' ⋙ Y.fn} {σ : ∀ x, T.obj (b x) ⟶ T'.obj (b x)}
    (h : ∀ x, Y.fn.map (σ x) = τ.app (b x)) (ε : T ⋙ Slice.func m ⟶ T' ⋙ Slice.func m)
    (hε : ∀ x, ε.app (b x) = (Slice.func m).map (σ x)) :
    whiskerRight ε Z.fn = Slice.push m τ :=
  hb.whiskerLeft_injective D (hT.comp D hZ) (hT'.comp D hZ) fun x =>
    (congrArg Z.fn.map (hε x)).trans (Slice.map_eq_push m (h x))

/-- The transformation which is given on the base by `σ` exists after `m`. -/
def Slice.Extends (b : I → A) (σ : ∀ x, T.obj (b x) ⟶ T'.obj (b x)) (Z : Slice R) (m : Y ⟶ Z) :
    Prop :=
  ∃ ε : T ⋙ Slice.func m ⟶ T' ⋙ Slice.func m, ∀ x, ε.app (b x) = (Slice.func m).map (σ x)

variable {m} {σ : ∀ x, T.obj (b x) ⟶ T'.obj (b x)}

theorem Slice.Extends.comp (h : Slice.Extends b σ Z m) {Z' : Slice R} (m' : Z ⟶ Z') :
    Slice.Extends b σ Z' (m ≫ m') := by
  obtain ⟨ε, hε⟩ := h
  exact ⟨whiskerRight ε (Slice.func m'), fun x => congrArg (Slice.func m').map (hε x)⟩

theorem map_conj_comp {C : Type u} [Category.{v} C] {C' : Type u₁} [Category.{v} C'] (M : C ⥤ C')
    {a b a' b' : C} (p : a ⟶ b) (σ : b ⟶ b') (e : a' ≅ b') :
    M.map (p ≫ σ ≫ e.inv) ≫ M.map e.hom = M.map p ≫ M.map σ := by
  rw [← M.map_comp, ← M.map_comp]
  simp

theorem conj_eq {C : Type u} [Category.{v} C] {F F' : A ⥤ C} (τ : F ⟶ F') {a a' : A} (e : a ≅ a')
    {σ : F.obj a' ⟶ F'.obj a'} (h : σ = τ.app a') :
    F.map e.hom ≫ σ ≫ F'.map e.inv = τ.app a := by
  subst h
  rw [← τ.naturality, ← Functor.map_comp_assoc, e.hom_inv_id]
  simp

end Over

namespace Seq

open TransfiniteFunctors

variable {D : ShapeClass.{v, t}} {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop}
  {R : Type (v + 1)} [Category.{v} R] {I : Type v} {i : I → R} {I₀ : Type v}
  {A : Type (v + 1)} [Category.{v} A] {b : I₀ → A}

/-- **The extension of transformations.** Let `T, T' : A → S` be `D`-functors to the last category
of a basic sequence over `R`, and `τ` a transformation between their composites with `S → R`. If
`τ` is the image of arrows `σ` of `S` on the base of `A`, the arrows `σ` come from a transformation
in an extension of `S`. It is over `τ` by `Slice.push_eq`. -/
theorem ext_trans (hG : GoodClass D Good) [HasDLimits D R] (hb : Cellular.{w'} D b)
    (s : Seq D Good i) (T T' : A ⥤ s.pt.cat) (hT : IsDFunctor D T) (hT' : IsDFunctor D T')
    (τ : T ⋙ s.pt.fn ⟶ T' ⋙ s.pt.fn) (σ : ∀ x, T.obj (b x) ⟶ T'.obj (b x))
    (h : ∀ x, s.pt.fn.map (σ x) = τ.app (b x)) : s.Ext (Slice.Extends b σ) := by
  induction hb generalizing s with
  | free b hb =>
    have := s.hasDLimits
    obtain ⟨ε, hε⟩ := (hb.bijective s.pt.cat T T' hT hT').2 (Discrete.natTrans fun x => σ x.as)
    refine .refl ⟨whiskerRight ε _, fun x => congrArg (Slice.func (𝟙 s.pt)).map ?_⟩
    exact congrArg (fun α => NatTrans.app α ⟨x⟩) hε
  | step b F _ hb hF ih =>
    have hFD : IsDFunctor D F := by
      rcases hF with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact h.isDFunctor
    obtain ⟨t, ht, ε, hε⟩ := ih s (F ⋙ T) (F ⋙ T') (hFD.comp D hT) (hFD.comp D hT')
      (whiskerLeft F τ) σ h
    have := t.hasDLimits
    let m := State.hom ht
    have hm : IsDFunctor D (Slice.func m) := isDFunctor_hom ht
    have key : WhiskerBijective D F t.pt.cat → s.Ext (Slice.Extends (fun x => F.obj (b x)) σ) := by
      intro h'
      obtain ⟨ε', hε'⟩ := (h' (T ⋙ Slice.func m) (T' ⋙ Slice.func m) (hT.comp D hm)
        (hT'.comp D hm)).2 ε
      exact ⟨t, ht, ε', fun x => (congrArg (fun α => NatTrans.app α (b x)) hε').trans (hε x)⟩
    obtain ⟨_, _, h'⟩ | ⟨_, _, _, _, _, h'⟩ | ⟨κ, p, q, γ, h'⟩ := hF
    · exact key (h'.bijective _)
    · exact key (h'.bijective _)
    · have h₁ := Slice.push_eq m hb.dGenerates t.isDFunctor_fn (hFD.comp D (hT.comp D hm))
        (hFD.comp D (hT'.comp D hm)) (τ := whiskerLeft F τ) (T := F ⋙ T) (T' := F ⋙ T') h ε hε
      have h₂ (y) : t.pt.fn.map (ε.app y) = (Slice.push m τ).app (F.obj y) :=
        congrArg (fun α => NatTrans.app α y) h₁
      obtain ⟨r, hr, h₃⟩ := t.ext_equalise hG (fun k => (T ⋙ Slice.func m).obj (F.obj (p k)))
        (fun k => (T' ⋙ Slice.func m).obj (F.obj (q k)))
        (fun k => (T ⋙ Slice.func m).map (γ k) ≫ ε.app (q k))
        (fun k => ε.app (p k) ≫ (T' ⋙ Slice.func m).map (γ k)) fun k => by
          rw [Functor.map_comp, Functor.map_comp]
          refine (congrArg _ (h₂ _)).trans (Eq.trans ?_ (congrArg (· ≫ _) (h₂ _)).symm)
          exact (Slice.push m τ).naturality (γ k)
      have := r.hasDLimits
      let m' := State.hom hr
      have hm' : IsDFunctor D (Slice.func m') := isDFunctor_hom hr
      obtain ⟨ε', hε'⟩ := h'.surjective r.pt.cat (T ⋙ Slice.func m ⋙ Slice.func m')
        (T' ⋙ Slice.func m ⋙ Slice.func m') (whiskerRight ε (Slice.func m'))
        (hT.comp D (hm.comp D hm')) (hT'.comp D (hm.comp D hm')) fun k =>
          ((Slice.func m').map_comp _ _).symm.trans ((h₃ k).trans ((Slice.func m').map_comp _ _))
      refine .trans ht ⟨r, hr, ε', fun x => ?_⟩
      exact (congrArg (fun α => NatTrans.app α (b x)) hε').trans
        (congrArg (Slice.func m').map (hε x))
  | @colim K _ _ _ Ψ X _ G b c d hΨ₀ hΨ hX hb ih =>
    let B (k : K) : Ψ.obj k ⥤ X := Grothendieck.ι Ψ k ⋙ G
    let σ' (k : K) (x : I₀) : (B k ⋙ T).obj (b k x) ⟶ (B k ⋙ T').obj (b k x) :=
      T.map (d.e k x).hom ≫ σ x ≫ T'.map (d.e k x).inv
    have hσ (k : K) (x : I₀) : s.pt.fn.map (σ' k x) = τ.app (G.obj ⟨k, b k x⟩) := by
      rw [Functor.map_comp, Functor.map_comp]
      exact conj_eq τ (d.e k x) (h x)
    obtain ⟨t, ht, h'⟩ := s.exists_all hG (A := Shrink.{v} K)
      (fun k => Slice.Extends (b ((equivShrink K).symm k)) (σ' _)) (fun k t r h h' ht => ht.comp _)
      fun k t ht => by
        let k' := (equivShrink K).symm k
        have hm : IsDFunctor D (Slice.func (State.hom ht)) := isDFunctor_hom ht
        obtain ⟨r, hr, ε, hε⟩ := ih k' t (B k' ⋙ T ⋙ Slice.func (State.hom ht))
          (B k' ⋙ T' ⋙ Slice.func (State.hom ht))
          ((hX.isPseudoCocone.2 k').comp D (hT.comp D hm))
          ((hX.isPseudoCocone.2 k').comp D (hT'.comp D hm))
          (whiskerLeft (B k') (Slice.push (State.hom ht) τ))
          (fun x => (Slice.func (State.hom ht)).map (σ' k' x))
          fun x => Slice.map_eq_push (T := T) (T' := T') (State.hom ht) (hσ k' x)
        exact ⟨r, hr, ε, hε⟩
    have := t.hasDLimits
    let m := State.hom ht
    have hm : IsDFunctor D (Slice.func m) := isDFunctor_hom ht
    have h'' (k : K) : Slice.Extends (b k) (σ' k) t.pt m := by
      obtain ⟨k, rfl⟩ := (equivShrink K).symm.surjective k
      exact h' k
    choose ε hε using h''
    obtain ⟨ε', hε'⟩ := hX.exists_trans hΨ d (fun k => (hb k).dGenerates) (H := T ⋙ Slice.func m)
      (H' := T' ⋙ Slice.func m) (hT.comp D hm) (hT'.comp D hm) ε
      (fun x => (Slice.func m).map (σ x)) fun k x => by
        exact (congrArg (· ≫ (Slice.func m).map (T'.map (d.e k x).hom)) (hε k x)).trans
          (map_conj_comp (Slice.func m) (T.map (d.e k x).hom) (σ x) (T'.mapIso (d.e k x)))
    exact ⟨t, ht, ε', hε'⟩
  | iso b b' e _ ih =>
    obtain ⟨t, ht, ε, hε⟩ := ih s T T' hT hT' τ
      (fun x => T.map (e x).hom ≫ σ x ≫ T'.map (e x).inv) fun x => by
        rw [Functor.map_comp, Functor.map_comp]
        exact conj_eq τ (e x) (h x)
    refine ⟨t, ht, ε, fun x => ?_⟩
    let m := State.hom ht
    have h₁ := conj_eq ε (e x).symm rfl
    rw [← h₁, hε]
    change (Slice.func m).map _ ≫ (Slice.func m).map _ ≫ (Slice.func m).map _ = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    simp only [Category.assoc, Iso.symm_hom, Iso.symm_inv]
    rw [← Functor.map_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    simp

end Seq

section Glue

variable {D : ShapeClass.{v, t}} {I : Type v} {K : Type w'} [SmallCategory K]
  {Ψ : K ⥤ Cat.{v, u}} {X : Type u} [Category.{v} X] {G : Grothendieck Ψ ⥤ X}
  {b : ∀ k, I → Ψ.obj k} {c : I → X}

theorem inv_comp_eq_of_comp {C : Type u} [Category.{v} C] {a b b' x : C} {p : a ⟶ b} {q : b ⟶ b'}
    {q' : b' ⟶ b} {i : a ≅ x} {j : b' ≅ x} (hq : q ≫ q' = 𝟙 _) (h : p ≫ q ≫ j.hom = i.hom) :
    i.inv ≫ p = j.inv ≫ q' := by
  rw [Iso.inv_comp_eq, ← h]
  simp [hq]

theorem eqToHom_comp_map_eqToHom {A : Type u₁} [Category.{v} A] {C : Type u} [Category.{v} C]
    (F : A ⥤ C) {x y : A} {a : C} (h₁ : a = F.obj x) (e : x = y) (h : a = F.obj y) :
    eqToHom h₁ ≫ F.map (eqToHom e) = eqToHom h := by
  subst e h₁
  simp

theorem ColimBase.compat_inv (d : ColimBase G b c) {k l : K} (f : k ⟶ l) (x : I) :
    (d.e k x).inv ≫ G.map (cocart f (b k x)) =
      (d.e l x).inv ≫ G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x).symm)) := by
  have h : (Grothendieck.ι Ψ l ⋙ G).map (eqToHom (d.tr f x)) ≫
      (Grothendieck.ι Ψ l ⋙ G).map (eqToHom (d.tr f x).symm) = 𝟙 _ := by
    rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
  exact inv_comp_eq_of_comp h (d.compat f x)

/-- **A `D`-functor on a 2-colimit** is defined by `D`-functors on the terms and transformations
which are coherent on the base, if the bases generate the terms. -/
theorem IsBicolimitD.exists_glue (h : IsBicolimitD D Ψ X G)
    (hΨ : ∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Ψ.map f).toFunctor) (d : ColimBase G b c)
    (hb : ∀ k, DGenerates D (b k)) {C : Type u} [Category.{v} C] [HasDLimits D C]
    (T : ∀ k, Ψ.obj k ⥤ C) (hT : ∀ k, IsDFunctor D (T k)) {y : I → C}
    (r : ∀ k x, (T k).obj (b k x) ≅ y x)
    (θ : ∀ {k l : K} (f : k ⟶ l), T k ⟶ (Ψ.map f).toFunctor ⋙ T l)
    (hθ : ∀ {k l : K} (f : k ⟶ l) x, (θ f).app (b k x) =
      (r k x).hom ≫ (r l x).inv ≫ (T l).map (eqToHom (d.tr f x).symm)) :
    ∃ (U : X ⥤ C) (j : ∀ k, (Grothendieck.ι Ψ k ⋙ G) ⋙ U ≅ T k), IsDFunctor D U ∧
      ∀ {k l : K} (f : k ⟶ l) (p : Ψ.obj k),
        U.map (G.map (cocart f p)) ≫ (j l).hom.app _ = (j k).hom.app p ≫ (θ f).app p := by
  have hD {k l : K} (f : k ⟶ l) : IsDFunctor D ((Ψ.map f).toFunctor ⋙ T l) :=
    (hΨ f).comp D (hT l)
  have hθ' {k l : K} (f : k ⟶ l) (x : I) (p : Ψ.obj k) (hp : p = b k x) : (θ f).app p =
      (T k).map (eqToHom hp) ≫ (r k x).hom ≫ (r l x).inv ≫
        (T l).map (eqToHom (by rw [hp, d.tr f x])) := by
    subst hp
    simp [hθ]
  have hid (k : K) : θ (𝟙 k) = eqToHom (by simp only [CategoryTheory.Functor.map_id]; rfl) := by
    refine (hb k).whiskerLeft_injective D (hT k) (hD _) fun x => ?_
    rw [hθ, eqToHom_app]
    simp [eqToHom_map]
  have hcomp (k l n : K) (f : k ⟶ l) (g : l ⟶ n) : θ (f ≫ g) =
      θ f ≫ whiskerLeft (Ψ.map f).toFunctor (θ g) ≫
        (eqToHom (by simp only [CategoryTheory.Functor.map_comp]; rfl) :
          (Ψ.map f).toFunctor ⋙ (Ψ.map g).toFunctor ⋙ T n ⟶ (Ψ.map (f ≫ g)).toFunctor ⋙ T n) := by
    refine (hb k).whiskerLeft_injective D (hT k) (hD _) fun x => ?_
    simp only [NatTrans.comp_app, whiskerLeft_app, eqToHom_app]
    rw [hθ, hθ, hθ' g x _ (d.tr f x)]
    simp [eqToHom_map]
  have hiso {k l : K} (f : k ⟶ l) : IsIso (θ f) := (hb k).isIso (hT k) (hD f) _ fun x => by
    rw [hθ]
    infer_instance
  let P : Grothendieck Ψ ⥤ C :=
    { obj := fun p => (T p.base).obj p.fiber
      map := fun {p q} a => (θ a.base).app p.fiber ≫ (T q.base).map a.fiber
      map_id := fun p => by
        refine (congrArg (· ≫ (T p.base).map (Grothendieck.Hom.fiber (𝟙 p)))
          ((congrArg (fun t => NatTrans.app t p.fiber) (hid p.base)).trans
            (eqToHom_app _ _))).trans ?_
        exact eqToHom_comp_map_eqToHom (T p.base) _
          (congrArg (fun F => F.toFunctor.obj p.fiber) (Ψ.map_id p.base)) rfl
      map_comp := fun a a' => by
        simp only [hcomp, NatTrans.comp_app, whiskerLeft_app, eqToHom_app, Grothendieck.comp_base,
          Grothendieck.comp_fiber, Functor.map_comp, Category.assoc, NatTrans.naturality_assoc,
          Functor.comp_map]
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ?_))
        exact (congrArg (· ≫ _) (eqToHom_comp_map_eqToHom (T _) _ _ rfl)).trans
          (Category.id_comp _) }
  let i (k : K) : Grothendieck.ι Ψ k ⋙ P ≅ T k :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (θ (𝟙 k)).app p ≫ (T k).map (eqToHom _ ≫ f) = (T k).map f
      rw [hid, eqToHom_app, Functor.map_comp, eqToHom_map]
      simp
  have hP : IsPseudoCoconeD D Ψ P := by
    refine ⟨fun a ha => ?_, fun k => (hT k).of_iso D (i k).symm⟩
    change IsIso ((θ a.base).app _ ≫ (T _).map a.fiber)
    infer_instance
  obtain ⟨U, hU, ⟨j⟩⟩ := h.exists_lift C P hP
  refine ⟨U, fun k => isoWhiskerLeft (Grothendieck.ι Ψ k) j ≪≫ i k, hU, fun {k l} f p => ?_⟩
  have h₁ : U.map (G.map (cocart f p)) ≫ j.hom.app _ = j.hom.app _ ≫ P.map (cocart f p) :=
    j.hom.naturality (cocart f p)
  have h₂ : P.map (cocart f p) = (θ f).app p :=
    (congrArg ((θ f).app p ≫ ·) ((T l).map_id _)).trans (Category.comp_id _)
  change U.map (G.map (cocart f p)) ≫ j.hom.app _ ≫ 𝟙 _ = (j.hom.app _ ≫ 𝟙 _) ≫ _
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans
    (Eq.trans ?_ (congrArg (· ≫ _) (Category.comp_id _)).symm)
  exact h₁.trans (congrArg (_ ≫ ·) h₂)

end Glue

section Lift

variable {D : ShapeClass.{v, t}} {I : Type v} {A : Type u₁} [Category.{v} A]
  {R : Type u} [Category.{v} R] {Y Z : Slice R}

/-- The functor `G : A → R`, whose values on the base are the images of the objects `y`, is lifted
after `m`. -/
def Slice.LiftsTo (D : ShapeClass.{v, t}) (G : A ⥤ R) (b : I → A) (y : I → Y.cat)
    (e : ∀ x, Y.fn.obj (y x) ≅ G.obj (b x)) (Z : Slice R) (m : Y ⟶ Z) : Prop :=
  ∃ (T : A ⥤ Z.cat) (q : T ⋙ Z.fn ⟶ G) (r : ∀ x, T.obj (b x) ≅ (Slice.func m).obj (y x)),
    IsDFunctor D T ∧
      ∀ x, q.app (b x) = Z.fn.map (r x).hom ≫ m.iso.hom.app (y x) ≫ (e x).hom

variable {G : A ⥤ R} {b : I → A} {y : I → Y.cat} {e : ∀ x, Y.fn.obj (y x) ≅ G.obj (b x)}
  {m : Y ⟶ Z}

theorem Slice.isIso_of_lift (hb : DGenerates D b) (hZ : IsDFunctor D Z.fn) (hG : IsDFunctor D G)
    {T : A ⥤ Z.cat} (hT : IsDFunctor D T) (q : T ⋙ Z.fn ⟶ G)
    (r : ∀ x, T.obj (b x) ≅ (Slice.func m).obj (y x))
    (h : ∀ x, q.app (b x) = Z.fn.map (r x).hom ≫ m.iso.hom.app (y x) ≫ (e x).hom) : IsIso q :=
  hb.isIso (hT.comp D hZ) hG q fun x => by
    rw [h]
    infer_instance

theorem Slice.lift_comp {T : A ⥤ Z.cat} {q : T ⋙ Z.fn ⟶ G}
    {r : ∀ x, T.obj (b x) ≅ (Slice.func m).obj (y x)}
    (h : ∀ x, q.app (b x) = Z.fn.map (r x).hom ≫ m.iso.hom.app (y x) ≫ (e x).hom)
    {Z' : Slice R} (m' : Z ⟶ Z') (x : I) :
    (whiskerLeft T m'.iso.hom ≫ q).app (b x) = Z'.fn.map ((Slice.func m').mapIso (r x)).hom ≫
      (m ≫ m').iso.hom.app (y x) ≫ (e x).hom := by
  have h₁ : Z'.fn.map ((Slice.func m').map (r x).hom) ≫ m'.iso.hom.app _ =
    m'.iso.hom.app _ ≫ Z.fn.map (r x).hom := m'.iso.hom.naturality (r x).hom
  change m'.iso.hom.app _ ≫ q.app (b x) = Z'.fn.map ((Slice.func m').map (r x).hom) ≫
    (m'.iso.hom.app _ ≫ m.iso.hom.app (y x)) ≫ (e x).hom
  rw [Category.assoc, reassoc_of% h₁, h]

theorem Slice.LiftsTo.comp (h : Slice.LiftsTo D G b y e Z m) {Z' : Slice R} (m' : Z ⟶ Z')
    (hm : IsDFunctor D (Slice.func m')) : Slice.LiftsTo D G b y e Z' (m ≫ m') := by
  obtain ⟨T, q, r, hT, h⟩ := h
  exact ⟨T ⋙ Slice.func m', _, fun x => (Slice.func m').mapIso (r x), hT.comp D hm,
    Slice.lift_comp h m'⟩

/-- The lifting of a functor on `A'` from the lifting of its restriction along `F`. -/
theorem Slice.LiftsTo.of_comp {A' : Type u₁} [Category.{v} A'] {F : A ⥤ A'} {G' : A' ⥤ R}
    {e : ∀ x, Y.fn.obj (y x) ≅ G'.obj (F.obj (b x))} (T : A ⥤ Z.cat) (q : T ⋙ Z.fn ⟶ F ⋙ G')
    (r : ∀ x, T.obj (b x) ≅ (Slice.func m).obj (y x))
    (h : ∀ x, q.app (b x) = Z.fn.map (r x).hom ≫ m.iso.hom.app (y x) ≫ (e x).hom)
    (T' : A' ⥤ Z.cat) (hT' : IsDFunctor D T') (i : F ⋙ T' ≅ T)
    (hq : ∃ q' : T' ⋙ Z.fn ⟶ G', whiskerLeft F q' = whiskerRight i.hom Z.fn ≫ q) :
    Slice.LiftsTo D G' (fun x => F.obj (b x)) y e Z m := by
  obtain ⟨q', hq'⟩ := hq
  refine ⟨T', q', fun x => i.app (b x) ≪≫ r x, hT', fun x => ?_⟩
  refine (congrArg (fun α => NatTrans.app α (b x)) hq').trans ?_
  change Z.fn.map (i.hom.app (b x)) ≫ q.app (b x) = Z.fn.map (i.hom.app (b x) ≫ (r x).hom) ≫ _
  rw [h, Functor.map_comp, Category.assoc]

end Lift

namespace Seq

open TransfiniteFunctors

variable {D : ShapeClass.{v, t}} {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop}
  {R : Type (v + 1)} [Category.{v} R] {I : Type v} {i : I → R}

/-- Arrows which are invertible in `R` are invertible in an extension. -/
theorem ext_invert (hG : GoodClass D Good) [HasDLimits D R] (s : Seq D Good i) {κ : Type v}
    {a b : κ → s.pt.cat} (w : ∀ k, a k ⟶ b k) (hw : ∀ k, IsIso (s.pt.fn.map (w k))) :
    s.Ext fun _ m => ∀ k, IsIso ((Slice.func m).map (w k)) := by
  obtain ⟨t, ht, γ, hγ⟩ := s.ext_adjoin hG b a fun k => inv (s.pt.fn.map (w k))
  let m := State.hom ht
  let w' (k : κ) := (Slice.func m).map (w k)
  have hw' (k : κ) : t.pt.fn.map (w' k) = _ := Slice.map_func (State.hom ht) (w k)
  have h₁ (k : κ) : t.pt.fn.map (w' k ≫ γ k) = t.pt.fn.map (𝟙 _) := by
    rw [Functor.map_comp, hw', hγ, CategoryTheory.Functor.map_id]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, IsIso.hom_inv_id_assoc]
    exact Iso.hom_inv_id_app _ _
  have h₂ (k : κ) : t.pt.fn.map (γ k ≫ w' k) = t.pt.fn.map (𝟙 _) := by
    rw [Functor.map_comp, hw', hγ, CategoryTheory.Functor.map_id]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, IsIso.inv_hom_id_assoc]
    exact Iso.hom_inv_id_app _ _
  obtain ⟨r, hr, h⟩ := t.ext_equalise hG (κ := κ ⊕ κ)
    (Sum.elim (fun k => (Slice.func m).obj (a k)) fun k => (Slice.func m).obj (b k))
    (Sum.elim (fun k => (Slice.func m).obj (a k)) fun k => (Slice.func m).obj (b k))
    (fun k => Sum.rec (fun k => w' k ≫ γ k) (fun k => γ k ≫ w' k) k)
    (fun k => Sum.rec (fun _ => 𝟙 _) (fun _ => 𝟙 _) k) (by rintro (k | k); exacts [h₁ k, h₂ k])
  let m' := State.hom hr
  exact .trans ht ⟨r, hr, fun k => ⟨(Slice.func m').map (γ k),
    ((Slice.func m').map_comp _ _).symm.trans ((h (.inl k)).trans ((Slice.func m').map_id _)),
    ((Slice.func m').map_comp _ _).symm.trans ((h (.inr k)).trans ((Slice.func m').map_id _))⟩⟩

variable {I₀ : Type v} {A : Type (v + 1)} [Category.{v} A] {b : I₀ → A}

theorem lift_comp_aux {C : Type u} [Category.{v} C] {a b c d e f g h : C} {p : a ⟶ b} {i : b ⟶ c}
    {j : c ⟶ b} {s : b ⟶ d} {t : d ⟶ e} {l : e ⟶ f} {m : f ⟶ g} {l' : e ⟶ h} {m' : h ⟶ g}
    (h₁ : i ≫ j = 𝟙 _) (h₂ : l' ≫ m' = l ≫ m) :
    p ≫ i ≫ (j ≫ s ≫ t ≫ l) ≫ m = p ≫ s ≫ (t ≫ l') ≫ m' := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂]

theorem lift_colim_aux {C : Type u} [Category.{v} C] {a b c d e f g : C} {p : a ⟶ b} {q : b ⟶ c}
    {s : c ⟶ d} {t : d ⟶ e} {i : e ⟶ f} {j : f ⟶ e} {k : a ⟶ g} {l : g ⟶ a}
    (h₁ : i ≫ j = 𝟙 _) (h₂ : k ≫ l = 𝟙 _) :
    (p ≫ q ≫ s ≫ t ≫ i) ≫ j = k ≫ (l ≫ p ≫ q) ≫ s ≫ t := by
  simp only [Category.assoc]
  rw [h₁, reassoc_of% h₂, Category.comp_id]

/-- **The lifting of functors.** Let `G : A → R` be a `D`-functor on a stage of a basic sequence. If
its values on the base are the images of objects `y` of the last category of a basic sequence over
`R`, then `G` is lifted to an extension, with the given values on the base. -/
theorem ext_functor (hG : GoodClass D Good) [HasDLimits D R] (hb : Cellular.{w'} D b)
    (s : Seq D Good i) (G : A ⥤ R) (hG' : IsDFunctor D G) (y : I₀ → s.pt.cat)
    (e : ∀ x, s.pt.fn.obj (y x) ≅ G.obj (b x)) : s.Ext (Slice.LiftsTo D G b y e) := by
  induction hb generalizing s with
  | free b hb =>
    have := s.hasDLimits
    obtain ⟨T, hT, ⟨j⟩⟩ := hb.exists_lift s.pt.cat (Discrete.functor y)
    obtain ⟨q, hq⟩ := (hb.bijective R (T ⋙ s.pt.fn) G (hT.comp D s.isDFunctor_fn) hG').2
      (whiskerRight j.hom s.pt.fn ≫ Discrete.natTrans fun x => (e x.as).hom)
    refine .refl ⟨T, q, fun x => j.app ⟨x⟩, hT, fun x => ?_⟩
    refine (congrArg (fun α => NatTrans.app α ⟨x⟩) hq).trans ?_
    exact congrArg (s.pt.fn.map (j.hom.app ⟨x⟩) ≫ ·) (Category.id_comp _).symm
  | step b F _ hb hF ih =>
    have hFD : IsDFunctor D F := by
      rcases hF with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact h.isDFunctor
    obtain ⟨t, ht, T, q, r, hT, h⟩ := ih s (F ⋙ G) (hFD.comp D hG') y e
    have hq : IsIso q := Slice.isIso_of_lift hb.dGenerates t.isDFunctor_fn (hFD.comp D hG') hT q r h
    have hn {p p' : _} (u : p ⟶ p') : t.pt.fn.map (T.map u) ≫ q.app p' =
      q.app p ≫ G.map (F.map u) := q.naturality u
    have key (t' : Seq D Good i) (ht' : t ≤ t') (T' : _ ⥤ t'.pt.cat) (hT' : IsDFunctor D T')
        (j : F ⋙ T' ≅ T ⋙ Slice.func (State.hom ht')) (hq : ∃ q' : T' ⋙ t'.pt.fn ⟶ G,
          whiskerLeft F q' = whiskerRight j.hom t'.pt.fn ≫
            whiskerLeft T (State.hom ht').iso.hom ≫ q) :
        s.Ext (Slice.LiftsTo D G (fun x => F.obj (b x)) y e) :=
      .trans ht ⟨t', ht', .of_comp _ _ _ (Slice.lift_comp h (State.hom ht')) T' hT' j hq⟩
    obtain ⟨κ, w, h'⟩ | ⟨κ, a, a', f, g, h'⟩ | ⟨κ, a, a', γ, h'⟩ := hF
    · obtain ⟨t', ht', hw⟩ := t.ext_invert hG (fun k => T.map (w k).hom) fun k => by
        have := h'.isIso_map k
        have : IsIso (t.pt.fn.map (T.map (w k).hom) ≫ q.app (w k).right) := by
          rw [hn]
          infer_instance
        exact IsIso.of_isIso_comp_right _ (q.app (w k).right)
      have := t'.hasDLimits
      obtain ⟨T', hT', ⟨j⟩⟩ := h'.exists_lift t'.pt.cat (T ⋙ Slice.func (State.hom ht'))
        (hT.comp D (isDFunctor_hom ht')) hw
      exact key t' ht' T' hT' j
        ((h'.bijective R _ _ (hT'.comp D t'.isDFunctor_fn) hG').2 _)
    · obtain ⟨t', ht', hw⟩ := t.ext_equalise hG _ _ (fun k => T.map (f k)) (fun k => T.map (g k))
        fun k => by rw [← cancel_mono (q.app (a' k)), hn, hn, h'.map_eq]
      have := t'.hasDLimits
      obtain ⟨T', hT', ⟨j⟩⟩ := h'.exists_lift t'.pt.cat (T ⋙ Slice.func (State.hom ht'))
        (hT.comp D (isDFunctor_hom ht')) hw
      exact key t' ht' T' hT' j
        ((h'.bijective R _ _ (hT'.comp D t'.isDFunctor_fn) hG').2 _)
    · obtain ⟨t', ht', β, hβ⟩ := t.ext_adjoin hG (fun k => T.obj (a k)) (fun k => T.obj (a' k))
        fun k => q.app (a k) ≫ G.map (γ k) ≫ inv (q.app (a' k))
      have := t'.hasDLimits
      let m := State.hom ht'
      obtain ⟨T', j, hT', hj⟩ := h'.exists_lift t'.pt.cat (T ⋙ Slice.func m) β
        (hT.comp D (isDFunctor_hom ht'))
      refine key t' ht' T' hT' j (h'.surjective R _ _ _ (hT'.comp D t'.isDFunctor_fn) hG'
        fun k => ?_)
      have h₁ : t'.pt.fn.map (T'.map (γ k)) ≫ t'.pt.fn.map (j.hom.app (a' k)) =
          t'.pt.fn.map (j.hom.app (a k)) ≫ t'.pt.fn.map (β k) := by
        rw [← Functor.map_comp, hj, Functor.map_comp]
      change t'.pt.fn.map (T'.map (γ k)) ≫ t'.pt.fn.map (j.hom.app (a' k)) ≫
        m.iso.hom.app (T.obj (a' k)) ≫ q.app (a' k) = (t'.pt.fn.map (j.hom.app (a k)) ≫
          m.iso.hom.app (T.obj (a k)) ≫ q.app (a k)) ≫ G.map (γ k)
      rw [reassoc_of% h₁, hβ]
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_app_assoc, IsIso.inv_hom_id, Category.comp_id]
  | @colim K _ _ _ Ψ X _ B b c d hΨ₀ hΨ hX hb ih =>
    let E (k : K) : Ψ.obj k ⥤ X := Grothendieck.ι Ψ k ⋙ B
    have hE (k : K) : IsDFunctor D (E k) := hX.isPseudoCocone.2 k
    let e' (k : K) (x : I₀) : s.pt.fn.obj (y x) ≅ (E k ⋙ G).obj (b k x) :=
      e x ≪≫ G.mapIso (d.e k x).symm
    -- the functors on the terms
    obtain ⟨t, ht, h₀⟩ := s.exists_all hG (A := Shrink.{v} K)
      (fun k => Slice.LiftsTo D (E _ ⋙ G) (b ((equivShrink K).symm k)) y (e' _))
      (fun k t r h h' ht => ht.comp _ (isDFunctor_hom h')) fun k t ht => by
        obtain ⟨r, hr, T, q, r', hT, h⟩ := ih ((equivShrink K).symm k) t (E _ ⋙ G)
          ((hE _).comp D hG') (fun x => (Slice.func (State.hom ht)).obj (y x))
          fun x => (State.hom ht).iso.app (y x) ≪≫ e' _ x
        refine ⟨r, hr, T, q, r', hT, fun x => (h x).trans ?_⟩
        exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
    have h₀ (k : K) : Slice.LiftsTo D (E k ⋙ G) (b k) y (e' k) t.pt (State.hom ht) := by
      obtain ⟨k, rfl⟩ := (equivShrink K).symm.surjective k
      exact h₀ k
    choose T q r hT hq using h₀
    let m := State.hom ht
    have hqi (k : K) : IsIso (q k) := Slice.isIso_of_lift (hb k).dGenerates t.isDFunctor_fn
      ((hE k).comp D hG') (hT k) (q k) (r k) (hq k)
    -- the transformations between them
    let τ {k l : K} (f : k ⟶ l) : T k ⋙ t.pt.fn ⟶ ((Ψ.map f).toFunctor ⋙ T l) ⋙ t.pt.fn :=
      q k ≫ whiskerRight (Grothendieck.ιNatTrans f) (B ⋙ G) ≫
        whiskerLeft (Ψ.map f).toFunctor (inv (q l))
    let σ {k l : K} (f : k ⟶ l) (x : I₀) : (T k).obj (b k x) ⟶
        ((Ψ.map f).toFunctor ⋙ T l).obj (b k x) :=
      (r k x).hom ≫ (r l x).inv ≫ (T l).map (eqToHom (d.tr f x).symm)
    have hτ {k l : K} (f : k ⟶ l) (p) : (τ f).app p ≫ (q l).app _ =
        (q k).app p ≫ G.map (B.map (cocart f p)) := by
      simp [τ]
    have hσ {k l : K} (f : k ⟶ l) (x : I₀) : t.pt.fn.map (σ f x) = (τ f).app (b k x) := by
      have h₁ : t.pt.fn.map ((T l).map (eqToHom (d.tr f x).symm)) ≫ (q l).app _ =
        (q l).app (b l x) ≫ G.map (B.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x).symm))) :=
          (q l).naturality _
      have h₂ := congrArg G.map (d.compat_inv f x)
      rw [Functor.map_comp, Functor.map_comp] at h₂
      rw [← cancel_mono ((q l).app _), hτ, hq, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      rw [h₁, hq]
      have h₃ : t.pt.fn.map (r l x).inv ≫ t.pt.fn.map (r l x).hom = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      exact lift_comp_aux h₃ h₂
    obtain ⟨u, hu, h₁⟩ := t.exists_all hG (A := Σ p : Shrink.{v} K × Shrink.{v} K,
        PLift ((equivShrink K).symm p.1 ≤ (equivShrink K).symm p.2))
      (fun p => Slice.Extends (b _) (σ (homOfLE p.2.down))) (fun k t r h h' ht => ht.comp _)
      fun p u hu => by
        have hm : IsDFunctor D (Slice.func (State.hom hu)) := isDFunctor_hom hu
        exact u.ext_trans hG (hb _) (T _ ⋙ Slice.func (State.hom hu))
          (((Ψ.map (homOfLE p.2.down)).toFunctor ⋙ T _) ⋙ Slice.func (State.hom hu))
          ((hT _).comp D hm) (((hΨ _).comp D (hT _)).comp D hm)
          (Slice.push (State.hom hu) (τ (homOfLE p.2.down)))
          (fun x => (Slice.func (State.hom hu)).map (σ (homOfLE p.2.down) x))
          fun x => Slice.map_eq_push (State.hom hu) (hσ _ x)
    have h₁ {k l : K} (f : k ⟶ l) : Slice.Extends (b k) (σ f) u.pt (State.hom hu) := by
      obtain ⟨k, rfl⟩ := (equivShrink K).symm.surjective k
      obtain ⟨l, rfl⟩ := (equivShrink K).symm.surjective l
      exact h₁ ⟨(k, l), ⟨leOfHom f⟩⟩
    choose θ hθ using @h₁
    let m' := State.hom hu
    have hm' : IsDFunctor D (Slice.func m') := isDFunctor_hom hu
    -- the functor on the 2-colimit
    have := u.hasDLimits
    obtain ⟨U, j, hU, hj⟩ := hX.exists_glue hΨ d (fun k => (hb k).dGenerates)
      (fun k => T k ⋙ Slice.func m') (fun k => (hT k).comp D hm')
      (fun k x => (Slice.func m').mapIso (r k x)) (fun f => θ f) fun {k l} f x => by
        rw [hθ]
        change _ = (Slice.func m').map _ ≫ (Slice.func m').map _ ≫ (Slice.func m').map _
        rw [← Functor.map_comp, ← Functor.map_comp]
    let q' (k : K) : (T k ⋙ Slice.func m') ⋙ u.pt.fn ⟶ E k ⋙ G :=
      whiskerLeft (T k) m'.iso.hom ≫ q k
    have hq' {k l : K} (f : k ⟶ l) (p) : u.pt.fn.map ((θ f).app p) ≫ (q' l).app _ =
        (q' k).app p ≫ G.map (B.map (cocart f p)) := by
      have h₂ : u.pt.fn.map ((θ f).app p) = _ := congrArg (fun α => NatTrans.app α p)
        (Slice.push_eq m' (hb k).dGenerates u.isDFunctor_fn ((hT k).comp D hm')
          (((hΨ f).comp D (hT l)).comp D hm') (hσ f) (θ f) (hθ f))
      rw [h₂]
      change (m'.iso.hom.app _ ≫ (τ f).app p ≫ m'.iso.inv.app _) ≫ m'.iso.hom.app _ ≫
        (q l).app _ = (m'.iso.hom.app _ ≫ (q k).app p) ≫ _
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_app_assoc, hτ]
    let α (k : K) : Grothendieck.ι Ψ k ⋙ (B ⋙ U ⋙ u.pt.fn) ⟶ Grothendieck.ι Ψ k ⋙ (B ⋙ G) :=
      whiskerRight (j k).hom u.pt.fn ≫ q' k
    obtain ⟨Q, hQ⟩ := (hX.bijective R (U ⋙ u.pt.fn) G (hU.comp D u.isDFunctor_fn) hG').2
      { app := fun a => (α a.base).app a.fiber
        naturality := fun _ _ a => naturality_of_fibres α (fun {k l} f p => by
          change u.pt.fn.map (U.map (B.map (cocart f p))) ≫ u.pt.fn.map ((j l).hom.app _) ≫
            (q' l).app _ = (u.pt.fn.map ((j k).hom.app p) ≫ (q' k).app p) ≫ _
          rw [← Functor.map_comp_assoc, hj, Functor.map_comp_assoc, hq', Category.assoc]
          rfl) a }
    obtain ⟨k⟩ := ‹Nonempty K›
    refine .trans ht ⟨u, hu, U, Q, fun x => (U.mapIso (d.e k x)).symm ≪≫ (j k).app (b k x) ≪≫
      (Slice.func m').mapIso (r k x), hU, fun x => ?_⟩
    have h₂ : u.pt.fn.map (U.map (d.e k x).hom) ≫ Q.app (c x) =
      Q.app (B.obj ⟨k, b k x⟩) ≫ G.map (d.e k x).hom := Q.naturality (d.e k x).hom
    have h₃ : Q.app (B.obj ⟨k, b k x⟩) = u.pt.fn.map ((j k).hom.app (b k x)) ≫
      (q' k).app (b k x) := congrArg (fun β => NatTrans.app β (⟨k, b k x⟩ : Grothendieck Ψ)) hQ
    have h₄ : (q' k).app (b k x) = _ := Slice.lift_comp (hq k) m' x
    rw [← cancel_epi (u.pt.fn.map (U.map (d.e k x).hom)), h₂, h₃, h₄]
    have h₅ : G.map (d.e k x).inv ≫ G.map (d.e k x).hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    have h₆ : u.pt.fn.map (U.map (d.e k x).hom) ≫ u.pt.fn.map (U.map (d.e k x).inv) = 𝟙 _ := by
      rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
    have h₇ : u.pt.fn.map ((U.mapIso (d.e k x)).symm ≪≫ (j k).app (b k x) ≪≫
        (Slice.func m').mapIso (r k x)).hom = u.pt.fn.map (U.map (d.e k x).inv) ≫
          u.pt.fn.map ((j k).hom.app (b k x)) ≫ u.pt.fn.map ((Slice.func m').map (r k x).hom) :=
      (u.pt.fn.map_comp _ _).trans (congrArg (_ ≫ ·) (u.pt.fn.map_comp _ _))
    exact (lift_colim_aux h₅ h₆).trans (congrArg (fun z => _ ≫ z ≫ _) h₇).symm
  | iso b b' e' _ ih =>
    obtain ⟨t, ht, T, q, r, hT, h⟩ := ih s G hG' y fun x => e x ≪≫ G.mapIso (e' x).symm
    refine ⟨t, ht, T, q, fun x => T.mapIso (e' x).symm ≪≫ r x, hT, fun x => ?_⟩
    have h₁ : t.pt.fn.map (T.map (e' x).inv) ≫ q.app (b x) = q.app (b' x) ≫ G.map (e' x).inv :=
      q.naturality (e' x).inv
    rw [← cancel_mono (G.map (e' x).inv), ← h₁, h]
    simp

end Seq

end

end LeanPool.FreeLimitCompletions
