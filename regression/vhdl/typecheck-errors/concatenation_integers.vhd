-- IEEE 1076-2008 9.2.5: the concatenation operators are predefined
-- for the one-dimensional array types; "a & b" with integer operands
-- requires an array type with element type integer to be visible.
entity concatenation_integers is
  port(a, b : in integer; o : out bit);
end;
architecture rtl of concatenation_integers is
begin
  o <= '1' when a & b = a & b else '0'; -- illegal: no & for two integers
end;
