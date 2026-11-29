-- IEEE 1076-2008 11.3: "each signal name in the sensitivity list shall be
-- a static signal name" (8.1): an indexed name with a non-static index
-- is not static.
entity sensitivity_nonstatic is
  port(a : in bit_vector(3 downto 0); i : in integer range 0 to 3; o : out bit);
end;
architecture rtl of sensitivity_nonstatic is
begin
  process(a(i)) -- illegal: i is not static
  begin
    o <= a(i);
  end process;
end;
