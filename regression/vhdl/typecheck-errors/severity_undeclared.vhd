-- IEEE 1076-2008 10.3: the expression of a severity clause "shall be of
-- the predefined type SEVERITY_LEVEL"; fatal is not declared at all.
-- VESTs tc1251.
entity severity_undeclared is
  port(a : in bit);
end;
architecture rtl of severity_undeclared is
begin
  process(a)
  begin
    assert a = '1' report "a" severity fatal; -- illegal: fatal is not declared
  end process;
end;
