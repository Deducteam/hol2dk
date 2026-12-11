/* Encoding of simple type theory */
constant symbol Set : TYPE;
constant symbol bool : Set;
constant symbol fun : Set → Set → Set;
injective symbol El : Set → TYPE;
rule El (fun $a $b) ↪ El $a → El $b;
injective symbol Prf : El bool → TYPE;

/* HOL-Light primitive constants, axioms and rules */
constant symbol = [A:Set] : El (fun A (fun A bool));
symbol el [A:Set] : El A;
symbol ε [A:Set] : El (fun (fun A bool) A);
symbol fun_ext [a b:Set] [f g : El (fun a b)] :
  (Π x, Prf (= (f x) (g x))) → Prf (= f g);
symbol prop_ext [p q : El bool] :
  (Prf p → Prf q) → (Prf q → Prf p) → Prf (= p q);
symbol REFL [a:Set] (t : El a) : Prf (= t t);
symbol MK_COMB [a b:Set] [s t : El (fun a b)] [u v : El a] :
  Prf (= s t) → Prf (= u v) → Prf (= (s u) (t v));
symbol EQ_MP [p q : El bool] : Prf (= p q) → Prf p → Prf q;
opaque symbol TRANS [a:Set] [x y z : El a] (xy: Prf (= x y)) (yz: Prf (= y z))
  : Prf (= x z)
≔ @EQ_MP (@= a x y) (@= a x z) (@MK_COMB a bool (@= a x) (@= a x) y z (@REFL (fun a bool) (@= a x)) yz) xy;
opaque symbol SYM [a:Set] [x y : El a] (xy: Prf (= x y)) : Prf (= y x)
≔ @EQ_MP (@= a x x) (@= a y x) (@MK_COMB a bool (@= a x) (@= a y) x x (@MK_COMB a (fun a bool) (@= a) (@= a) x y (@REFL (fun a (fun a bool)) (@= a)) xy) (@REFL a x)) (@REFL a x);

/* HOL-Light derived connectives */
constant symbol ∃₁ [A:Set] : El (fun (fun A bool) bool);
constant symbol ¬ : El (fun bool bool);
constant symbol ⊥ : El bool;
constant symbol ∨ : El (fun bool (fun bool bool));
constant symbol ∃ [A:Set] : El (fun (fun A bool) bool);
constant symbol ∀ [A:Set] : El (fun (fun A bool) bool);
constant symbol ⇒ : El (fun bool (fun bool bool));
constant symbol ∧ : El (fun bool (fun bool bool));
constant symbol ⊤ : El bool;

/* Natural deduction rules */
rule Prf (⇒ $p $q) ↪ Prf $p → Prf $q;
rule Prf (∀ $p) ↪ Π x, Prf ($p x);
symbol ⊤ᵢ : Prf ⊤;
symbol ∧ᵢ [p : El bool] : Prf p → Π [q : El bool], Prf q → Prf (∧ p q);
symbol ∧ₑ₁ [p q : El bool] : Prf (∧ p q) → Prf p;
symbol ∧ₑ₂ [p q : El bool] : Prf (∧ p q) → Prf q;
symbol ∃ᵢ [a:Set] (p : El a → El bool) t : Prf (p t) → Prf (∃ p);
symbol ∃ₑ [a:Set] [p : El a → El bool] :
  Prf (∃ (λ x, p x)) → Π [r : El bool], (Π x:El a, Prf (p x) → Prf r) → Prf r;
symbol ∨ᵢ₁ [p : El bool] : Prf p → Π q : El bool, Prf (∨ p q);
symbol ∨ᵢ₂ (p : El bool) [q : El bool] : Prf q → Prf (∨ p q);
symbol ∨ₑ [p q : El bool] :
  Prf (∨ p q) → Π [r : El bool], (Prf p → Prf r) → (Prf q → Prf r) → Prf r;
