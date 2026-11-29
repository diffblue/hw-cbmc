-- IEEE 1076-2008 11.3: "each signal name in the sensitivity list shall be
-- a static signal name"; a name that is not declared cannot be one.
entity sensitivity_undeclared is
  port(o : out bit);
end;
architecture rtl of sensitivity_undeclared is
begin
  process(zzz) -- illegal: zzz is not declared
  begin
    o <= '1';
  end process;
end;
