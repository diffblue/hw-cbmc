-- IEEE 1076-1993 8.7: the condition of an if statement "must be of type
-- BOOLEAN". (IEEE 1076-2008 9.2.9 applies the implicit condition
-- operator ?? to a bit, so this is legal in 2008.)
entity condition_bit_if is
  port(a : in bit; o : out bit);
end;
architecture rtl of condition_bit_if is
begin
  process(a)
  begin
    if a then -- illegal: a is a bit, not a boolean
      o <= '1';
    end if;
  end process;
end;
