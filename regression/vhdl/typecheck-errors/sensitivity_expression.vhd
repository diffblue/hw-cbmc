-- IEEE 1076-2008 11.3: "each signal name in the sensitivity list shall be
-- a static signal name"; a qualified expression is not a name.
entity sensitivity_expression is
  port(o : out bit);
end;
architecture rtl of sensitivity_expression is
begin
  process(bit_vector'("10")) -- illegal: not a signal name
  begin
    o <= '1';
  end process;
end;
