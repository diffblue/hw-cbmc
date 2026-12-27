-- IEEE 1076-2008 11.3: "each signal name in the sensitivity list shall be
-- a static signal name". A variable is not a signal.
entity sensitivity_variable is
  port(a : in bit; o : out bit);
end;
architecture rtl of sensitivity_variable is
  shared variable v : bit := '0';
begin
  process(a, v) -- illegal: v is a variable
  begin
    o <= a xor v;
  end process;
end;
