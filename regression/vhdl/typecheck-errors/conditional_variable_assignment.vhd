-- IEEE 1076-1993 8.5: a variable assignment has a single expression.
-- (IEEE 1076-2008 10.6.2.2 adds the conditional variable assignment.)
entity conditional_variable_assignment is
  port(a : in bit; o : out bit);
end;
architecture rtl of conditional_variable_assignment is
begin
  process(a)
    variable v : bit;
  begin
    v := '1' when a = '1' else '0'; -- illegal in VHDL-93
    o <= v;
  end process;
end;
