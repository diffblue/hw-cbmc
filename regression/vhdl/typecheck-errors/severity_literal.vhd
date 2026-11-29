-- IEEE 1076-2008 10.3: the expression of a severity clause "shall be of
-- the predefined type SEVERITY_LEVEL"; high is a literal of a user type.
entity severity_literal is
  port(a : in bit);
end;
architecture rtl of severity_literal is
  type level is (low, high);
begin
  process(a)
  begin
    assert a = '1' report "a" severity high; -- illegal: high is of type level
  end process;
end;
