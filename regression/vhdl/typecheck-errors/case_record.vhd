-- IEEE 1076-2008 10.9: the expression of a case statement "shall be of a
-- discrete type, or of a one-dimensional array type whose element base
-- type is a character type".
entity case_record is
  port(a : in bit; o : out bit);
end;
architecture rtl of case_record is
  type r is record
    x : bit;
  end record;
  signal s : r;
begin
  s.x <= a;
  process(s)
  begin
    case s is -- illegal: a record is not a discrete or character array type
      when others => o <= '0';
    end case;
  end process;
end;
