-- IEEE 1076-2008 9.2.5: the concatenation operators are predefined
-- for every one-dimensional array type; "c & c" has no predefined
-- operator because no array type with element type c is declared.
entity concatenation_scalars is
  port(o : out bit);
end;
architecture rtl of concatenation_scalars is
  type c is (red, green);
  signal a, b : c;
begin
  process(a, b)
  begin
    case a & b is -- illegal: no & for two values of type c
      when others => o <= '1';
    end case;
  end process;
end;
