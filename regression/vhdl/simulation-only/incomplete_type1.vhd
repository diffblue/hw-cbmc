-- IEEE 1076-2008 5.4.2: an incomplete type declaration allows an access
-- type to refer to itself; access types exist for simulation only
entity incomplete_type1 is
end;
architecture rtl of incomplete_type1 is
begin
  process
    type cell;
    type link is access cell;
    type cell is record
      value : integer;
      next_cell : link;
    end record;
    variable head : link;
  begin
    assert head = null;
    wait;
  end process;
end;
