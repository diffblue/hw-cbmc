-- IEEE 1076-2008 10.3: the expression of a severity clause "shall be of
-- the predefined type SEVERITY_LEVEL"; k is an integer. VESTs tc1249,
-- tc1252, tc1254, tc1255.
entity severity_type is
  port(a : in bit; k : in integer);
end;
architecture rtl of severity_type is
begin
  process(a)
  begin
    assert a = '1' report "a" severity k; -- illegal: k is not a severity_level
  end process;
end;
