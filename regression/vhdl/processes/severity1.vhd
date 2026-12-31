-- IEEE 1076-2008 10.3, 10.4: the severity clause of an assertion or
-- report statement is an expression of the predefined type
-- severity_level (16.3), with the literals note, warning, error and
-- failure; severity_level'high is failure (16.2.2). A user type may
-- overload the literals (5.2.2.1).

entity severity1 is
  port(
    clk : in bit;
    a   : in bit);
end;

architecture rtl of severity1 is

  type outcome is (success, failure);

  signal q : bit := '0';
  signal result : outcome := success;

begin

  process(clk)
  begin
    if clk'event and clk = '1' then
      q <= a;
      assert a = '1' report "a is low" severity note;
      assert a = '1' report "a is low" severity warning;
      assert a = '1' severity error;
      assert a = '1' severity severity_level'high;
      report "clock edge" severity note;
      report "clock edge";
      result <= failure; -- the literal of outcome
    end if;
  end process;

  p1: assert q = '0' or q = '1' severity failure;
  p2: assert q = q report "always" severity severity_level'low;

end;
