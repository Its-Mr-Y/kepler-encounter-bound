/* Optional Playwright smoke test. Run from the repository root. */
const {chromium}=require('playwright'), {pathToFileURL}=require('url'), path=require('path'), assert=require('node:assert/strict');
(async()=>{
const b=await chromium.launch({headless:true}), errors=[];
try{
const page=await b.newPage({acceptDownloads:true});
page.on('pageerror',e=>errors.push(e.message));page.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
const base=process.argv[2]||pathToFileURL(path.resolve(__dirname,'..','index.html')).href;
await page.goto(base);
for(const [width,height] of [[1440,960],[851,900],[390,844],[320,735]]){
await page.setViewportSize({width,height});await page.waitForTimeout(130);
assert(await page.evaluate(()=>document.body.scrollWidth<=window.innerWidth &&
 Array.from(document.querySelectorAll('button,output,dd,nav')).every(e=>e.clientWidth+1>=e.scrollWidth)));
console.log('Layout fits',width);

}
await page.setViewportSize({width:1152,height:820});
const val=async id=>page.locator('#'+id).textContent();
assert.equal(await val('smaller'),'539.3461017 km');
await page.locator('.preset [data-case="rounding"]').click();
assert.equal(await val('smaller'),'539.3461000 km');
await page.locator('[data-jump="pass"]').click();assert.equal(await val('range'),'1.5000 km');
await page.click('#full');
await page.click('[data-jump="end"]');await page.click('#play');await page.waitForTimeout(360);await page.click('#play');assert.ok(parseFloat(await val('elapsed'))<10);
await page.click('[data-case="shifted"]');assert.equal(await val('first'),'323.6577655 km');
await page.click('[data-case="circle"]');assert.ok(parseFloat(await val('smaller'))<475);
await page.locator('#miss').press('End');await page.locator('#gap').press('Home');await page.locator('#phase').press('End');await page.click('#zoom');
assert.equal(await val('smaller'),'63.7000000 km');
let [download]=await Promise.all([page.waitForEvent('download'),page.click('#csv')]);
assert.ok(require('fs').statSync(await download.path()).size>1000);
await page.goto(base+'?axis=8999.9999&gap=60&phase=0.5&miss=1.5&t=30&view=orbit');
assert.equal(await val('range'),'1.5000 km');assert.equal(await val('viewTitle'),'Orbit plane');
assert.deepEqual(errors,[]);console.log('Browser tests passed')
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
