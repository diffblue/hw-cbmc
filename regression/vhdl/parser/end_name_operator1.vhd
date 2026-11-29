-- IEEE 1076-2008 4.3: the designator after "end" of a subprogram body
-- shall repeat the designator of the subprogram specification
entity end_name_operator1 is end;
architecture rtl of end_name_operator1 is
  function "+"(a : bit) return bit is
  begin
    return a;
  end function "-";
begin
end;
