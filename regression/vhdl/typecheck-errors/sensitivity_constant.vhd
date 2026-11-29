-- IEEE 1076-2008 11.3: "each signal name in the sensitivity list shall be
-- a static signal name". A constant is not a signal.
entity sensitivity_constant is
  port(o : out bit);
end;
architecture rtl of sensitivity_constant is
  constant k : bit := '1';
begin
  process(k) -- illegal: k is a constant
  begin
    o <= k;
  end process;
end;
