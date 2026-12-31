-- IEEE 1076-2008 10.9: "Each choice in a case statement alternative
-- shall be of the same type as the expression"; the choice of a range
-- is checked before its value is taken.
entity case_choice_other_enum is
  port(o : out bit);
end;
architecture rtl of case_choice_other_enum is
  type colour is (red, green, blue);
  type size is (small, medium, large);
  signal c : colour;
begin
  process(c)
  begin
    case c is
      when red => o <= '1';
      when medium to large => o <= '0'; -- illegal: the bounds are of type size
    end case;
  end process;
end;
