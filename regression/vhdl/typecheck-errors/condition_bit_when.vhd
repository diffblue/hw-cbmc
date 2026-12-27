-- IEEE 1076-1993 9.5.1: each condition of a conditional signal
-- assignment "must be an expression of type BOOLEAN". (Legal in IEEE
-- 1076-2008 via the implicit condition operator ?? of 9.2.9.)
entity condition_bit_when is
  port(a : in bit; o : out bit);
end;
architecture rtl of condition_bit_when is
begin
  o <= '1' when a else '0'; -- illegal: a is a bit, not a boolean
end;
