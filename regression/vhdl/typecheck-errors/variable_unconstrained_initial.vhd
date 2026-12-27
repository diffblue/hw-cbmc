-- IEEE 1076-2008 6.4.2.4: the subtype indication of a variable
-- declaration shall denote a constrained subtype (likewise 1076-1993
-- 4.3.1.3); the initial value does not supply the constraint. VESTs
-- tc391.
entity variable_unconstrained_initial is
  port(o : out bit);
end;
architecture rtl of variable_unconstrained_initial is
begin
  process
    variable v : bit_vector := "00"; -- illegal: unconstrained
  begin
    o <= v(0);
  end process;
end;
