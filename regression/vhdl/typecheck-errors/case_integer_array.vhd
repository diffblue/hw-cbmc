-- IEEE 1076-2008 10.9: the expression of a case statement "shall be of a
-- discrete type, or of a one-dimensional array type whose element base
-- type is a character type"; integer is not a character type.
entity case_integer_array is
  port(a : in integer; o : out bit);
end;
architecture rtl of case_integer_array is
  type t is array (0 to 1) of integer;
  signal s : t;
begin
  s <= (a, a);
  process(s)
  begin
    case s is -- illegal: the element type integer is not a character type
      when others => o <= '0';
    end case;
  end process;
end;
