-- IEEE 1076-1993 8.2: the condition of an assertion "must be of the
-- predefined type BOOLEAN". (Legal in IEEE 1076-2008 via the implicit
-- condition operator ?? of 9.2.9.)
entity condition_bit_assert is
  port(a : in bit);
end;
architecture rtl of condition_bit_assert is
begin
  process(a)
  begin
    assert a; -- illegal: a is a bit, not a boolean
  end process;
end;
